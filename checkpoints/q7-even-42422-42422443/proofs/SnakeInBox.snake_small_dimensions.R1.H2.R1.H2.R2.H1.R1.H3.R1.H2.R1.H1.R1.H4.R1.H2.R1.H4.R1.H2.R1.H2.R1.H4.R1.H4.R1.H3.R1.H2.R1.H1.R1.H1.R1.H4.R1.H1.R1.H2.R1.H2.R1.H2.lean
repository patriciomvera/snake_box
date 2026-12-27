import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s20935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105100) (lf 57349) (lf 57349)) (node (lf 133053390700723) (lf 900819989085880374) (lf 133053390700723) (lf 133053390700723)) (node (lf 67626206978123) (lf 108861583835156) (lf 67626206978123) (lf 67626206978123)) (lf 17249050845)) (node (node (lf 5301739535) (lf 6862963500321660567580) (lf 5301739535) (lf 5301739535)) (node (lf 138551351525548) (lf 963883578008715342) (lf 138551351525548) (lf 138551351525548)) (node (lf 1990851) (lf 127555697705016) (lf 1990851) (lf 1990851)) (lf 3326229)) (node (node (lf 14698111123) (lf 7379535391378320605224) (lf 14698111123) (lf 14698111123)) (node (lf 15638077641) (lf 14966931530) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930637) (lf 8117477220718175928376) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 100617059377319) (lf 864786791067549742) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 1062972122370768988) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16309182643) (lf 107215269134352))) (node (node (node (lf 1105927) (lf 1135039060579942512) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 8043681241621995257920) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 9002812830075578630164) (lf 6241869909) (lf 6241869909)) (lf 2056439)) (node (node (lf 5570453523) (lf 7084369465202851627036) (lf 5570453523) (lf 5570453523)) (node (lf 1441222253865320480) (lf 1004418175020449804) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876165) (lf 13960298570) (lf 1876165) (lf 1876165)) (lf 3162411)) (node (node (lf 10537312397) (lf 8855392010868080934952) (lf 10537312397) (lf 10537312397)) (node (lf 51132458688581) (lf 1004413779524010034) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 909834882774548548) (lf 7584211051) (lf 7584211051)) (lf 3162467)) (node (node (lf 12416524455) (lf 9298113871936450363438) (lf 12416524455) (lf 12416524455)) (node (lf 64327672078421) (lf 120955675049996) (lf 64327672078421) (lf 64327672078421)) (lf 138554908754132) (lf 963877533110681628))) (node (node (node (lf 13423149190) (lf 105557411659792) (lf 13423149190) (lf 13423149190)) (node (lf 66524279136297) (lf 954873077803089992) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 127554489745446) (lf 121510733455517) (lf 121510733455517)) (lf 8658034801)) (node (node (lf 83418980840616371454885892) (lf 1080949679992700956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115943860034904130) (lf 1062972117538930708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908841) (lf 15570108504) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 1269911) (lf 8855274919476792344620) (lf 1269911) (lf 1269911)) (node (lf 1504245711217672206) (lf 1004418178778546244) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040714415) (lf 9003074065242245660740) (lf 16040714415) (lf 16040714415)) (lf 3506545)) (node (node (lf 1053937981860438154) (lf 1080969471201902644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 134705007206597) (lf 8117450174931155845132) (lf 134705007206597) (lf 134705007206597)) (lf 66528306077753) (lf 138551552344116))) (node (node (node (lf 15944059559941) (lf 1135017065582231568) (lf 15944059559941) (lf 15944059559941)) (node (lf 16845856947) (lf 954876376337989708) (lf 16845856947) (lf 16845856947)) (node (lf 193522637176864) (lf 9002893906963499352106) (lf 193522637176864) (lf 193522637176864)) (lf 3318163)) (node (node (lf 14429905047) (lf 774711502937882664) (lf 14429905047) (lf 14429905047)) (node (lf 7896134315035445444742) (lf 1004403883382341674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789159081) (lf 990906279176929330) (lf 132506789159081) (lf 132506789159081)) (lf 3260743)) (node (node (lf 12953329821) (lf 8855419034664868462636) (lf 12953329821) (lf 12953329821)) (node (lf 131955422773448) (lf 1062972121162809418) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085498367919587536) (lf 1044956073788506204) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441021)) (node (node (lf 131403384938639) (lf 963886874261880884) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713690646) (lf 1062963870664851468) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16980598971) (lf 900827140743299136)))) (node (node (node (node (lf 286739) (lf 138551552344140) (lf 286739) (lf 286739)) (node (lf 31339638579221) (lf 981884782378696758) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191309338) (lf 9932832788) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445872513900345131228)) (node (node (lf 11745222791) (lf 7600833263271384809500) (lf 11745222791) (lf 11745222791)) (node (lf 532543) (lf 1080980466855444564) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 111063828348996) (lf 7852597349) (lf 7852597349)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 7379562412976084877352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829174317131) (lf 720959) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016382146554406048989228) (lf 945857082723811384) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277145)) (node (node (lf 819750800968704134) (lf 900815588086579246) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8929206034056095482002) (lf 7231790286609372577804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528306159669) (lf 116561319460880))) (node (node (node (lf 1171591) (lf 900805692213133328) (lf 1171591) (lf 1171591)) (node (lf 100617327796375) (lf 954868679756578880) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 8707745989688981749780) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 14161191059) (lf 864776895462899740) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 1004393986301149204) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 129755928952906) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 8117288054694580748428) (lf 1080956277599633448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688525) (lf 1062972119552196658) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960527) (lf 990906280384888900) (lf 7449960527) (lf 7449960527)) (lf 3342691)) (node (node (lf 1908905) (lf 954863182198259764) (lf 1908905) (lf 1908905)) (node (lf 64327672045637) (lf 7231925394598193938444) (lf 64327672045637) (lf 64327672045637)) (lf 2023543) (lf 878307491996762156))) (node (node (node (lf 9597722763) (lf 8053489680) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023593) (lf 1135017065582264392) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666338460) (lf 882796792335859750) (lf 121510666338460) (lf 121510666338460)) (lf 8657969217)) (node (node (lf 14295474325) (lf 8043735265026314502172) (lf 14295474325) (lf 14295474325)) (node (lf 97926681115943859833552900) (lf 14966636582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 129757136912476) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 1237135) (lf 864785694508711980) (lf 1237135) (lf 1237135)) (node (lf 114912858300559) (lf 1099000917779185732) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926084186217) (lf 945870284513755210) (lf 70926084186217) (lf 70926084186217)) (lf 3309941)) (node (node (lf 164933992292364) (lf 963880277192015924) (lf 164933992292364) (lf 164933992292364)) (node (lf 1098999269653364932) (lf 7453376395475658784780) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 113643749955258445950943288) (lf 1135014320695902262))) (node (node (node (lf 42334217805837) (lf 138546787221520) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227823600260169882) (lf 1080980466318344268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 11946098738) (lf 942187) (lf 942187)) (lf 3383707)) (node (node (lf 1515669) (lf 900812289283096616) (lf 1515669) (lf 1515669)) (node (lf 1646665) (lf 1004418177033715754) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 990889780731117618) (lf 7315742795) (lf 7315742795)) (lf 3244363)) (node (node (lf 417827) (lf 819750793317351470) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 122610312151132) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 1062970465587003480) (lf 1990771) (lf 1990771)) (lf 3383707)) (node (node (lf 1071961176664227982) (lf 981902372551442484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 8560280119092047478796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298289549712696230074) (lf 927848738507571264)))) (node (node (node (node (lf 1597575) (lf 963886881576763476) (lf 1597575) (lf 1597575)) (node (lf 1387172460663054386) (lf 900822185156345914) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 121510733373595) (lf 134150351650836) (lf 121510733373595) (lf 121510733373595)) (lf 1007727)) (node (node (lf 1224996691971784716) (lf 8855211860285916020764) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 1135039055815180400) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 127556503011396) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 10478164982626875818004) (lf 7822320299542938452008) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233316286277107722) (lf 15570821224) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091565) (lf 8707908139066776682552) (lf 139104396091565) (lf 139104396091565)) (lf 3318163)) (node (node (lf 1035927981531652230) (lf 900815591039369262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327403610195) (lf 6567788564747913576460) (lf 64327403610195) (lf 64327403610195)) (lf 68727597867061) (lf 13087211536))) (node (node (node (lf 11208351879) (lf 864783491727163408) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 105561169952832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 9002956945263654748180) (lf 8389369941) (lf 8389369941)) (lf 1958079)) (node (node (lf 14161240211) (lf 900805692481929244) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 1004400583371014164) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 15570960488) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 221199) (lf 819749693805723692) (lf 221199) (lf 221199)) (node (lf 59928551661581) (lf 1004413779926663224) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194347) (lf 9002956971651933814852) (lf 16175194347) (lf 16175194347)) (lf 3309929)) (node (node (lf 90067113590792198824411146) (lf 954865381221548084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632852) (lf 8117396131735627300876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647) (lf 1135014320024813612))) (node (node (node (lf 11476787339) (lf 105558217064464) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 8855392028460266979400) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 101166478721066) (lf 1827035) (lf 1827035)) (lf 17248952513)) (node (node (lf 1237139) (lf 8043744272225569259548) (lf 1237139) (lf 1237139)) (node (lf 125358554259650) (lf 1004411579695415334) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807456308923179341512744) (lf 134156257230956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 900814491527741484) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297862) (lf 122608834773062) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200706664) (lf 8560235117180634153034) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424633)) (node (node (lf 1417357) (lf 116553870311476) (lf 1417357) (lf 1417357)) (node (lf 1098999269653250196) (lf 7748542315054057996300) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389615731) (lf 954870335869190202))) (node (node (node (lf 94568470126730) (lf 6715371533333206204444) (lf 94568470126730) (lf 94568470126730)) (node (lf 12550774941) (lf 117655797940300) (lf 12550774941) (lf 12550774941)) (node (lf 1925349) (lf 134152364916786) (lf 1925349) (lf 1925349)) (lf 3326221)) (node (node (lf 3959660571) (lf 92367030222888) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745221) (lf 1099000916034355242) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 7453367412465659838520) (lf 15906726059) (lf 15906726059)) (lf 3375437)) (node (node (lf 15302230184) (lf 1080959575597154350) (lf 15302230184) (lf 15302230184)) (node (lf 120410953392339) (lf 122609640079442) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 8707908158857985982556) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 32439150206995) (lf 138546787582004) (lf 32439150206995) (lf 32439150206995)) (node (lf 5973401673) (lf 91269397528596) (lf 5973401673) (lf 5973401673)) (lf 68727329366109) (lf 1080971125838446656)))) (node (node (node (node (lf 106662426919046) (lf 981902379597906006) (lf 106662426919046) (lf 106662426919046)) (node (lf 93696104730989123407855654) (lf 981886981401952314) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 7748434233061047418900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105591)) (node (node (lf 149535729000460) (lf 7822203199355556839452) (lf 149535729000460) (lf 149535729000460)) (node (lf 1581121) (lf 1004403881369075724) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 115462009143366) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 14832345243) (lf 981877083783921704) (lf 14832345243) (lf 14832345243)) (node (lf 981897982089117834) (lf 16376127604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399415980) (lf 8707755023276515573828) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473761)) (node (node (lf 1333122668064743462) (lf 7896161322331974303790) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 64327135158341) (lf 111060070252556) (lf 64327135158341) (lf 64327135158341)) (lf 112434528969722038816768052) (lf 107212853116956))) (node (node (node (lf 13356032135) (lf 900814488306286608) (lf 13356032135) (lf 13356032135)) (node (lf 31339772813353) (lf 8855392024062220468288) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369885) (lf 107763280150566) (lf 8389369885) (lf 8389369885)) (lf 8658067577)) (node (node (lf 46732801187861) (lf 927827290380402716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 122609506353172) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 127557442535506) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 1319063) (lf 94566053478444) (lf 1319063) (lf 1319063)) (node (lf 12249124504285601153036) (lf 1099000916973879352) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 8560280149878373056580) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 96218878664843) (lf 927847081589604404) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510330785941) (lf 7453367388276404027404) (lf 121510330785941) (lf 121510330785941)) (lf 16577781943) (lf 107214866432052))) (node (node (node (lf 13624500363) (lf 954873077803057168) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957909018) (lf 963880279473832008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241853473) (lf 127554758180906) (lf 6241853473) (lf 6241853473)) (lf 3219847)) (node (node (lf 12282159251) (lf 774711498374479912) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 1062972118746890278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 936859785113452594) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)) (node (node (lf 4362346513) (lf 8855392013067104190508) (lf 4362346513) (lf 4362346513)) (node (lf 132505178595529) (lf 122609506795594) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 8707854105766852788298) (lf 132507057856721) (lf 132507057856721)) (lf 3187075)) (node (node (lf 11142328850567594852366) (lf 8053686324) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 9002920912068589207564) (lf 48934106488855) (lf 48934106488855)) (lf 8255135803) (lf 107214866939962))) (node (node (node (lf 11544002701) (lf 756690507358601244) (lf 11544002701) (lf 11544002701)) (node (lf 16980123821) (lf 131949449314380) (lf 16980123821) (lf 16980123821)) (node (lf 1990887) (lf 13960151096) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 10537361547) (lf 819747496258879528) (lf 10537361547) (lf 10537361547)) (node (lf 15638012103) (lf 14966784056) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 8117450199120411656248) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 30239724216359) (lf 819750797746552878) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 122610311200856) (lf 120410819158163) (lf 120410819158163)) (lf 16577880275) (lf 107213926793232)) (node (node (lf 92487031301390908245950482) (lf 7822284278442500816950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901705) (lf 93468420816916) (lf 8120901705) (lf 8120901705)) (lf 14020102025498824900700) (lf 109964249989192))))) (node (node (node (node (node (lf 155653) (lf 119859854393420) (lf 155653) (lf 155653)) (node (lf 133053122240658) (lf 954863182198439990) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398212635) (lf 111060607123476) (lf 51133398212635) (lf 51133398212635)) (lf 16980549869)) (node (node (lf 5301985295) (lf 7084324429206577840156) (lf 5301985295) (lf 5301985295)) (node (lf 138551351525532) (lf 981897976518230094) (lf 138551351525532) (lf 138551351525532)) (node (lf 1089999768121016514) (lf 129754720993336) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375389)) (node (node (lf 12550627467) (lf 837761894768394280) (lf 12550627467) (lf 12550627467)) (node (lf 1044949476249747652) (lf 1827024) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930605) (lf 8707773031077955321912) (lf 68727060930605) (lf 68727060930605)) (lf 3391829)) (node (node (lf 96218610196615) (lf 7822284274044454305838) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 1099000919389798492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9224480056519836713138) (lf 109964249595920))) (node (node (node (lf 2617368583) (lf 138546787582019) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669491) (lf 900825486644019264) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869901) (lf 7453367392674450538516) (lf 6241869901) (lf 6241869901)) (lf 2056431)) (node (node (lf 10134659219) (lf 819740899189112860) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705568800) (lf 122604942458892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 13556711498) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 121506572181645) (lf 954855488033030184) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710789) (lf 122609506598962) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 8117477227315245695044) (lf 7584211047) (lf 7584211047)) (lf 3195235)) (node (node (lf 15637749927) (lf 864791188308672564) (lf 15637749927) (lf 15637749927)) (node (lf 64327403610181) (lf 127552744914956) (lf 64327403610181) (lf 64327403610181)) (lf 134706416615636) (lf 107212853674012))) (node (node (node (lf 2885787659) (lf 109955995041808) (lf 2885787659) (lf 2885787659)) (node (lf 35737953542185) (lf 963880277192048712) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 129753513033766) (lf 139103053766813) (lf 139103053766813)) (lf 1056889)) (node (node (lf 10182981059645553156100) (lf 85769960652828) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97926090784102505085681668) (lf 1099000914557960212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 15838576728) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 1269903) (lf 7379562415175108132908) (lf 1269903) (lf 1269903)) (node (lf 1504262753983479822) (lf 122608700555332) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8855513644349823500462) (lf 8707773038774536716358) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539313)) (node (node (lf 1053944578930204810) (lf 105561169854516) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121510330671253) (lf 8560172032700990390284) (lf 121510330671253) (lf 121510330671253)) (lf 66528305946681) (lf 878304194132918326))) (node (node (node (lf 24740957921293) (lf 116553870311440) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758555) (lf 1135020364117164108) (lf 12550758555) (lf 12550758555)) (node (lf 193522637144096) (lf 101167015591986) (lf 193522637144096) (lf 193522637144096)) (lf 3326211)) (node (node (lf 1237141) (lf 7822203205952626606120) (lf 1237141) (lf 1237141)) (node (lf 8486430125394151096454) (lf 1004410480452206634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 1044949474705473586) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293511)) (node (node (lf 1581217) (lf 1080958476622889004) (lf 1581217) (lf 1581217)) (node (lf 16107839688) (lf 1099000918181838922) (lf 16107839688) (lf 16107839688)) (node (lf 1153054011731837136) (lf 1044950569250914386) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506557)) (node (node (lf 855780147877691534) (lf 981901273039798324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 8707809035685718540300) (lf 135804116066455) (lf 135804116066455)) (lf 16846315739) (lf 105558217064483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080977173353726030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864371) (lf 1135007169977974838) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 120956211920916) (lf 121510733439179) (lf 121510733439179)) (lf 1056891)) (node (node (lf 13892706439) (lf 7822194192156302082076) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 9298239993616737894484) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 13960249412) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 1286173) (lf 864783492532666408) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 1564760) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824868412175078228012) (lf 9002956965054864048184) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359067)) (node (node (lf 1035927981531660455) (lf 7822320302841473335342) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (lf 68727329415253) (lf 117660831105040))) (node (node (node (lf 1237127) (lf 85767007469584) (lf 1237127) (lf 1237127)) (node (lf 135801968418983) (lf 963875879145537600) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 9002893894868871446548) (lf 68725718605901) (lf 68725718605901)) (lf 2023647)) (node (node (lf 12013723795) (lf 8043645193033766928412) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 1004396185324437524) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 14094565458) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 270359) (lf 1134999473396580392) (lf 270359) (lf 270359)) (node (lf 59928551710733) (lf 1099000916571226162) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927759) (lf 1062963874422947908) (lf 7449927759) (lf 7449927759)) (lf 3178857)) (node (node (lf 15637881001) (lf 1080963973643681844) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 7231952416195958210572) (lf 51132995510293) (lf 51132995510293)) (lf 8121147507) (lf 107213927055404))) (node (node (node (lf 10403029131) (lf 864791188308672528) (lf 10403029131) (lf 10403029131)) (node (lf 11511308765289750364200) (lf 7896134315027861192776) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1135028616763703452) (lf 9002893904764476096550) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056833)) (node (node (lf 116558702747794) (lf 8855392004271011168284) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276696404162) (lf 1004400584578973734) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129453998121) (lf 134155183489116) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 1564823) (lf 900814488574951468) (lf 1564823) (lf 1564823)) (node (lf 131405666967751) (lf 1004413780866187334) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657386792662171752) (lf 990906280787542090) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342709)) (node (node (lf 1417387) (lf 109959216431156) (lf 1417387) (lf 1417387)) (node (lf 990909030104334484) (lf 936857583540027404) (lf 990909030104334484) (lf 990909030104334484)) (lf 113643749955258445950812216) (lf 878307492936286266))) (node (node (node (lf 81000834017446539126980612) (lf 1080980466318344208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953542829) (lf 116556286296140) (lf 12953542829) (lf 12953542829)) (node (lf 942147) (lf 120958225186866) (lf 942147) (lf 942147)) (lf 3244301)) (node (node (lf 1515681) (lf 92364077432872) (lf 1515681) (lf 1515681)) (node (lf 48933166964805) (lf 122606955724842) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742763) (lf 8560280139982768406578) (lf 7315742763) (lf 7315742763)) (lf 3260747)) (node (node (lf 15369347241) (lf 864786790262145070) (lf 15369347241) (lf 15369347241)) (node (lf 102157552558725185994768402) (lf 129757339058284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 1062977062656868440) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 8781505959233624260750) (lf 117655797940276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 8707854071681992327180) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701) (lf 954870336271843392)))) (node (node (node (node (lf 1204363) (lf 1080980466318344227) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 963872580610654266) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 7305712375291212873748) (lf 120410684874907) (lf 120410684874907)) (lf 974959)) (node (node (lf 149534722342924) (lf 774704905868115996) (lf 149534722342924) (lf 149534722342924)) (node (lf 1564859) (lf 122608700391487) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 129755526299716) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 10478164982626875817996) (lf 900812292504485928) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314800843) (lf 15571083368) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 9003074058645175894072) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375457)) (node (node (lf 1384489) (lf 9298059828740921819182) (lf 1384489) (lf 1384489)) (node (lf 48933972369429) (lf 97865930522636) (lf 48933972369429) (lf 48933972369429)) (lf 66528305913909) (lf 138551552344080))) (node (node (node (lf 13355835527) (lf 92364077334544) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1135012667535753280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 93469628776486) (lf 6241820701) (lf 6241820701)) (lf 1827007)) (node (node (lf 14161436819) (lf 7896107269240841109532) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 15839395948) (lf 15638257863) (lf 15638257863)) (lf 3375413)) (node (node (lf 188431) (lf 864785690750517292) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 122609506648120) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 990899676335767620) (lf 16175194343) (lf 16175194343)) (lf 3178861)) (node (node (lf 90068884478223274941366282) (lf 102262634922036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 8560117989505461846028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986667575) (lf 878307492130979886))) (node (node (node (lf 13624270987) (lf 954868679756480528) (lf 13624270987) (lf 13624270987)) (node (lf 12953526441) (lf 954873080219074632) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 107763548586026) (lf 1827031) (lf 1827031)) (lf 141304157569216)) (node (node (lf 1237127) (lf 963856090218020892) (lf 1237127) (lf 1237127)) (node (lf 47834058006599) (lf 1004418176765280294) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 8707746006181656166450) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205)) (node (node (lf 2214830097) (lf 954857684640301100) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125297806) (lf 1004423676470984774) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 8707809069770579001418) (lf 132507192107241) (lf 132507192107241)) (lf 3449251)) (node (node (lf 1941677) (lf 117653516156980) (lf 1941677) (lf 1941677)) (node (lf 1761367) (lf 909804096448970764) (lf 1761367) (lf 1761367)) (lf 8389615707) (lf 963877535123947578))) (node (node (node (lf 10470137994) (lf 7084306414808068325404) (lf 10470137994) (lf 10470137994)) (node (lf 16980074669) (lf 1135024762163740748) (lf 16980074669) (lf 16980074669)) (node (lf 1990885) (lf 107764488110136) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 6107144219) (lf 1134999473396023336) (lf 6107144219) (lf 6107144219)) (node (lf 114912455614661) (lf 12819251250) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 936856486981173304) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 1867944) (lf 95665565106222) (lf 1867944) (lf 1867944)) (node (lf 133605092925651) (lf 1004423677276291154) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 9003056064037875679324) (lf 16846332147) (lf 16846332147)) (lf 107215269134371)) (node (node (lf 63225878454323) (lf 837769594302578742) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120901719) (lf 7231871355800711905300) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419804) (lf 107215269593152)))) (node (node (node (node (lf 1409392645) (lf 117660831383638) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 900825483691229248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 801722103438393364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105583)) (node (node (lf 1204243) (lf 864776894657495068) (lf 1204243) (lf 1204243)) (node (lf 1441187619047669792) (lf 1004410478438940684) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1941733) (lf 13288276038) (lf 1941733) (lf 1941733)) (lf 3326247)) (node (node (lf 10805813397) (lf 92367030419496) (lf 10805813397) (lf 10805813397)) (node (lf 1053955576127045770) (lf 16376389748) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135037413930598572) (lf 9002902928456405270596) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490145)) (node (node (lf 162734700691497) (lf 8043735274921919152174) (lf 162734700691497) (lf 162734700691497)) (node (lf 46734814781461) (lf 13959790604) (lf 46734814781461) (lf 46734814781461)) (lf 112434676543674628493180980) (lf 878301993364799516))) (node (node (node (lf 1384583) (lf 1080958476085461008) (lf 1384583) (lf 1384583)) (node (lf 66524279136309) (lf 954868682172563520) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 13960003622) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 10182981046450943836164) (lf 954848888547278876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 1004418175557320724) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 129756465823826) (lf 16577781959) (lf 16577781959)) (lf 3326265)) (node (node (lf 1319055) (lf 7084369473998944649260) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 1004411581708681284) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 8707854102468317904964) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 102815948431499) (lf 954868679756480564) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319301) (lf 936856484028383244) (lf 134704470319301) (lf 134704470319301)) (lf 16577650871) (lf 13086851124))) (node (node (node (lf 7453250302387237781643) (lf 963880277192015888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104751532957843482) (lf 9298122893429356281928) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193522637176920) (lf 134151828045866) (lf 193522637176920) (lf 193522637176920)) (lf 3227907)) (node (node (lf 14429642899) (lf 6715389554328785485864) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 1099000915765919782) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404841) (lf 8117477217419641045042) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 270353) (lf 954857687056285740) (lf 270353) (lf 270353)) (node (lf 131955422773448) (lf 1004418179181199434) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419314385) (lf 9003074068540780544074) (lf 141303419314385) (lf 141303419314385)) (lf 3375485)) (node (node (lf 11142328850567594819598) (lf 138546787221556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 945870280353005580) (lf 65426781003847) (lf 65426781003847)) (lf 16980599027) (lf 1135014320964337722))) (node (node (node (lf 1171471) (lf 6420241642551826022428) (lf 1171471) (lf 1171471)) (node (lf 16980123805) (lf 138546787582028) (lf 16980123805) (lf 16980123805)) (node (lf 1892547) (lf 115461069619256) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 12550643867) (lf 7822239234749645635624) (lf 12550643867) (lf 12550643867)) (node (lf 128107132035269) (lf 13154902084) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 8707746009480191049784) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440975)) (node (node (lf 88859811084653856798556166) (lf 7379535394676855488558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 127550328864831) (lf 133605361377491) (lf 133605361377491)) (lf 16577880243) (lf 13086654480)) (node (node (lf 102816619585683) (lf 864791192066850870) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900403601495457864) (lf 97866467393556) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 16980599029) (lf 113262784528460))))) (node (node (node (node (node (lf 90119) (lf 131954482479180) (lf 90119) (lf 90119)) (node (lf 133053390676114) (lf 100063611813942) (lf 133053390676114) (lf 133053390676114)) (node (lf 50033349713947) (lf 13959856148) (lf 50033349713947) (lf 50033349713947)) (lf 16980549853)) (node (node (lf 11745222795) (lf 7379472334386467536924) (lf 11745222795) (lf 11745222795)) (node (lf 138550948757660) (lf 963886876543598676) (lf 138550948757660) (lf 138550948757660)) (node (lf 1876069) (lf 134152767569976) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 14698111115) (lf 7896044225443127574568) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 14094426194) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1044949475108126776) (lf 62129722466349) (lf 62129722466349)) (lf 3424597)) (node (node (lf 127005875314855) (lf 864786794020339758) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 1099008066416705644) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157) (lf 13086851088))) (node (node (node (lf 2617434119) (lf 138551552344184) (lf 2617434119) (lf 2617434119)) (node (lf 101717107859607) (lf 9298059838636526469184) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 7748515297854340235284) (lf 8389369947) (lf 8389369947)) (lf 2056415)) (node (node (lf 10403094675) (lf 819740902141902876) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 1062972117002059788) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 120959835799626) (lf 7449944167) (lf 7449944167)) (lf 3326251)) (node (node (lf 14832345237) (lf 9298113868637915480104) (lf 14832345237) (lf 14832345237)) (node (lf 42336231399437) (lf 1004418177570586674) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 8707773037675025088580) (lf 7584211023) (lf 7584211023)) (lf 3228003)) (node (node (lf 1515689) (lf 900819985864507444) (lf 1515689) (lf 1515689)) (node (lf 48933972254741) (lf 129751768203276) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980628) (lf 1135014318951071772))) (node (node (node (lf 5033271307) (lf 5100699664) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023605) (lf 981894675969966152) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053717661) (lf 134151559610406) (lf 139103053717661) (lf 139103053717661)) (lf 8658034753)) (node (node (lf 10537312403) (lf 1134992876326453276) (lf 10537312403) (lf 10537312403)) (node (lf 97926681079912863791333380) (lf 1004396186532397094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 16375513176) (lf 62129454227497) (lf 62129454227497)) (lf 3408193)) (node (node (lf 1564827) (lf 864785691555921964) (lf 1564827) (lf 1564827)) (node (lf 1504262753983447054) (lf 1004423676336767044) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1974385) (lf 990906280519106630) (lf 1974385) (lf 1974385)) (lf 3178869)) (node (node (lf 1417261) (lf 1135012667535654964) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 8707745985290935238668) (lf 134705007206549) (lf 134705007206549)) (lf 66527500640313) (lf 107214598144054))) (node (node (node (lf 42333143965709) (lf 131948912148496) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845856939) (lf 963886874261880908) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 107764085456946) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 1515671) (lf 819747494782468136) (lf 1515671) (lf 1515671)) (node (lf 8486466154191170060422) (lf 1004411579963850794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 1098992670234017842) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342663)) (node (node (lf 319523) (lf 9298239971626505338924) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 122609641062482) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 8560280157574954451026) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539325)) (node (node (lf 1071961176664260774) (lf 1080980466318344244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 990868890010189836) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250203) (lf 105558217089088)))) (node (node (node (node (lf 1138823) (lf 113262784872526) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 7379562422871689527354) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 127553281785876) (lf 138003542139091) (lf 138003542139091)) (lf 1056879)) (node (node (lf 13892968591) (lf 7895981168451274506268) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 1135023662652391508) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 13154058308) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 15944730714125) (lf 7822284270745919422504) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 1826904) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 1098979471933505592) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)) (node (node (lf 1035923583082487942) (lf 7896107279136445759534) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51133264076883) (lf 8707529812508821061644) (lf 51133264076883) (lf 51133264076883)) (lf 68727329415221) (lf 119859854393360))) (node (node (node (lf 1368199) (lf 1134992876326060048) (lf 1368199) (lf 1368199)) (node (lf 7010591510958326464662) (lf 981890277923455040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 8707773011286746021908) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 14161207443) (lf 864776898415689756) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 12819005460) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1704024) (lf 7449927751) (lf 7449927751)) (lf 3522863)) (node (node (lf 270351) (lf 7822203208151649861676) (lf 270351) (lf 270351)) (node (lf 59929625468997) (lf 1004410481391730744) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 945863679793578052) (lf 7449927727) (lf 7449927727)) (lf 3211625)) (node (node (lf 1400875) (lf 100063611633716) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 7453313345080875483148) (lf 64327672045589) (lf 64327672045589)) (lf 8121147479) (lf 927848737165393964))) (node (node (node (lf 11476770955) (lf 100063611633680) (lf 11476770955) (lf 11476770955)) (node (lf 106115288719529) (lf 927851482454802504) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944732) (lf 1098969576328855590) (lf 138553297944732) (lf 138553297944732)) (lf 17249050865)) (node (node (lf 1237015) (lf 954848890963263516) (lf 1237015) (lf 1237015)) (node (lf 116561655931074) (lf 1004403883113906214) (lf 116561655931074) (lf 116561655931074)) (node (lf 66527500509225) (lf 129757942218856) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 1826967) (lf 7896107278036934131756) (lf 1826967) (lf 1826967)) (node (lf 114912858267791) (lf 122609506762822) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657395039200723052) (lf 1044949476316086346) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619)) (node (node (lf 15906218155) (lf 1135017065582231604) (lf 15906218155) (lf 15906218155)) (node (lf 1098999269653364884) (lf 8707754992490189996044) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 113643749955258445145505848) (lf 107214866579514))) (node (node (node (lf 81000834017453136196747268) (lf 116556286296080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953542813) (lf 1135023662652096588) (lf 12953542813) (lf 12953542813)) (node (lf 106994141370981130044981282) (lf 127555295051826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260685)) (node (node (lf 101165808402580) (lf 954855485616848936) (lf 101165808402580) (lf 101165808402580)) (node (lf 57729259987013) (lf 1004423674591936554) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 9003001997752602951730) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 1409192) (lf 900815587817979950) (lf 1409192) (lf 1409192)) (node (lf 102158438002440724053245970) (lf 134155385569396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1099005860212703320) (lf 7852679219) (lf 7852679219)) (lf 3441023)) (node (node (lf 1466419) (lf 119854821228596) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8707908114877520871436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732019293) (lf 963877535526600768)))) (node (node (node (node (lf 1597579) (lf 1080980466318344259) (lf 1597579) (lf 1597579)) (node (lf 31339772796967) (lf 102262635069498) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 7453286327881157722132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093889000144529899582)) (node (node (lf 1224996691971784716) (lf 9297933718055750565916) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564855) (lf 12818939916) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 134153572876356) (lf 1908965) (lf 1908965)) (lf 3522847)) (node (node (lf 86322065875085) (lf 9298059825442386935848) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439435) (lf 15839518828) (lf 120410416439435) (lf 120410416439435)) (node (lf 9298240007368016167084) (lf 7453376426261984362564) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408225)) (node (node (lf 57728185999399) (lf 954858784151928878) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 101164465455116) (lf 51132995625029) (lf 51132995625029)) (lf 68727329169461) (lf 774704900767768604))) (node (node (node (lf 11208417415) (lf 954855485616750608) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 7822347334334842257472) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 97867675353126) (lf 8389369933) (lf 8389369933)) (lf 9445859000902036996286)) (node (node (lf 7748434236364146507923) (lf 900805695434719260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 1004411578487455764) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 16376266868) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 10551816850932691550222) (lf 954857684640104492) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12249124504285601153092) (lf 1004418177973239864) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194319) (lf 1062957271447437380) (lf 16175194319) (lf 16175194319)) (lf 3244397)) (node (node (lf 90068884532266470469812234) (lf 900825483422728244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510330785989) (lf 8707691942095406694412) (lf 121510330785989) (lf 121510330785989)) (lf 16577880279) (lf 107214061633582))) (node (node (node (lf 11476885643) (lf 105561169854480) (lf 11476885643) (lf 11476885643)) (node (lf 105565532897448) (lf 9298113886230101524552) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 111062083518506) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 1499287) (lf 9298140883638609985564) (lf 1499287) (lf 1499287)) (node (lf 47834057990151) (lf 122606687289382) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487591464) (lf 936857586090164274) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227973)) (node (node (lf 4362346525) (lf 1080958476085723180) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125265038) (lf 1062972120894373958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 1044946171204403274) (lf 132507192107217) (lf 132507192107217)) (lf 3506553)) (node (node (lf 15906218125) (lf 119852807847988) (lf 15906218125) (lf 15906218125)) (node (lf 48934106587207) (lf 8117477196528920117260) (lf 48934106587207) (lf 48934106587207)) (lf 8389615675) (lf 981891933633462330))) (node (node (node (lf 11543879818) (lf 756690504405811228) (lf 11543879818) (lf 11543879818)) (node (lf 16980074653) (lf 119854821228620) (lf 16980074653) (lf 16980074653)) (node (lf 1876163) (lf 108863999754296) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 6107389979) (lf 7084369471799921393704) (lf 6107389979) (lf 6107389979)) (node (lf 13490512069) (lf 14966734898) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 7748515317645549535288) (lf 16040943787) (lf 16040943787)) (lf 3457357)) (node (node (lf 1867948) (lf 7084369475098456277038) (lf 1867948) (lf 1867948)) (node (lf 118211795902611) (lf 1062972121699680338) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 9003074085033454960744) (lf 16443662547) (lf 16443662547)) (lf 107212852920336)) (node (node (lf 32439284424723) (lf 7379562420672666271798) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973385289) (lf 747678907909849108) (lf 5973385289) (lf 5973385289)) (lf 14020102025499227619420) (lf 1135014321366990912)))) (node (node (node (node (lf 4630618117) (lf 1135024766928781398) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 7822320312737077985344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 8117369114535909539860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105567)) (node (node (lf 3422724115) (lf 85767007666204) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253865320504) (lf 1004411577950584844) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547845) (lf 127556637229126) (lf 16443547845) (lf 16443547845)) (lf 3375401)) (node (node (lf 10805813389) (lf 1134999473396219944) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173196812426) (lf 1004410480989077554) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399366828) (lf 936859786321412164) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3514795)) (node (node (lf 12416524455) (lf 8855392014166615818286) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 115458116829196) (lf 64327135158293) (lf 64327135158293)) (lf 1135041812513980628) (lf 878307490923020316))) (node (node (node (lf 1646727) (lf 954858784151683088) (lf 1646727) (lf 1646727)) (node (lf 35737953558569) (lf 9298122889031309770816) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 115459861659686) (lf 68725718491165) (lf 68725718491165)) (lf 1056893)) (node (node (lf 10182981059645553156114) (lf 963856087936237596) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 46734412161093) (lf 122605479329812) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 134154512400466) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 1564833) (lf 8855256905078282829868) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 1004413780731969604) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 8707908145663846449220) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 837765199746654346) (lf 963875879145439284) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 117112149942421) (lf 7748515293456293724172) (lf 117112149942421) (lf 117112149942421)) (lf 1112522164304265398) (lf 113262784528436))) (node (node (node (lf 1155085) (lf 981894675969933328) (lf 1155085) (lf 1155085)) (node (lf 12550824107) (lf 981894677983346760) (lf 12550824107) (lf 12550824107)) (node (lf 193520221224992) (lf 7231952432688632627242) (lf 193520221224992) (lf 193520221224992)) (lf 3285391)) (node (node (lf 12282159239) (lf 7379472340983537303592) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 14966669354) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 945870282903142450) (lf 132506789388489) (lf 132506789388489)) (lf 3162439)) (node (node (lf 532513) (lf 8855401020266358947884) (lf 532513) (lf 532513)) (node (lf 14027440328) (lf 122609103208522) (lf 14027440328) (lf 14027440328)) (node (lf 9445818464107210014928) (lf 990907380701823058) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3391869)) (node (node (lf 96218744414351) (lf 963883575726948404) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 990906276626792460) (lf 47834326425623) (lf 47834326425623)) (lf 16980599019) (lf 900825483422728227))) (node (node (node (lf 1140973575) (lf 774704901304713244) (lf 1140973575) (lf 1140973575)) (node (lf 16979959965) (lf 8855392031758801862734) (lf 16979959965) (lf 16979959965)) (node (lf 1990891) (lf 12348751928) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 14698127515) (lf 7896026211044618059816) (lf 14698127515) (lf 14698127515)) (node (lf 14027399365) (lf 14966882372) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 9002893914660080746552) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 88859811120682653817520134) (lf 7822257252446690033710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953375891) (lf 129757338239064) (lf 120410953375891) (lf 120410953375891)) (lf 16846315731) (lf 107214597963792)) (node (node (lf 133603213631667) (lf 9298023804341949300790) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 101165002326036) (lf 1794139) (lf 1794139)) (lf 16980599005) (lf 116553870311459))))) (node (node (node (node (node (lf 155655) (lf 13087211596) (lf 155655) (lf 155655)) (node (lf 1089973376620322962) (lf 954863184614424630) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12765696388745191374874) (lf 115458653700116) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16980484317)) (node (node (lf 13892706443) (lf 774704902915325980) (lf 13892706443) (lf 13892706443)) (node (lf 138551351410844) (lf 981901275053113428) (lf 138551351410844) (lf 138551351410844)) (node (lf 7315726437) (lf 108864805060676) (lf 7315726437) (lf 7315726437)) (lf 3440925)) (node (node (lf 14698373275) (lf 837761897721184296) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 14966997074) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 1062963873617641528) (lf 68726792233005) (lf 68726792233005)) (lf 3424599)) (node (node (lf 100617059360903) (lf 9298023799943902789678) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 81373255860236) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68727597867123) (lf 113262784528400))) (node (node (node (lf 4765048839) (lf 774704900767711248) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669479) (lf 927847081589702720) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 882786896731209748) (lf 6241869853) (lf 6241869853)) (lf 2056383)) (node (node (lf 12013707411) (lf 7379562406379015110684) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119008) (lf 1099000914021089292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 127556905664586) (lf 7986815079) (lf 7986815079)) (lf 3391789)) (node (node (lf 14832345229) (lf 9298122875837170237480) (lf 14832345229) (lf 14832345229)) (node (lf 59929625469003) (lf 122607492595762) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 9002920942854914785348) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 15637881001) (lf 100060658843700) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610133) (lf 134149814779916) (lf 64327403610133) (lf 64327403610133)) (lf 138554908639444) (lf 107213658980392))) (node (node (node (lf 5033517067) (lf 116553870114832) (lf 5033517067) (lf 5033517067)) (node (lf 66524279119913) (lf 109959216463944) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553297944788) (lf 8707664934791293583398) (lf 138553297944788) (lf 138553297944788)) (lf 1056881)) (node (node (lf 14295408787) (lf 927827293198991388) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115941660810297348) (lf 12819152934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 127558113624156) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 1826971) (lf 8855301941074556616748) (lf 1826971) (lf 1826971)) (node (lf 114912858300615) (lf 1062972120760156228) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 1098987168514900038) (lf 62129856946281) (lf 62129856946281)) (lf 3277173)) (node (node (lf 59926403964941) (lf 954873077803057204) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 9002893890470824935436) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950943320) (lf 107214598504502))) (node (node (node (lf 42334217707533) (lf 8053686288) (lf 42334217707533) (lf 42334217707533)) (node (lf 16845856923) (lf 981901273039798348) (lf 16845856923) (lf 16845856923)) (node (lf 942183) (lf 13960101938) (lf 942183) (lf 942183)) (lf 3482023)) (node (node (lf 1319061) (lf 864783491727261736) (lf 1319061) (lf 1319061)) (node (lf 8486466157489704943750) (lf 1004413778987139114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8117513246216660074546) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 352291) (lf 1135001672419835948) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 14966980696) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011597586640) (lf 1044956066809086040) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3359103)) (node (node (lf 1071961176664260750) (lf 116556286296116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 1062926485121859596) (lf 999917328870719638) (lf 999917328870719638)) (lf 16846119099) (lf 107215269232704)))) (node (node (node (node (lf 1204359) (lf 1135020368882270286) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 864793388137316410) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 129752305074196) (lf 121510733439131) (lf 121510733439131)) (lf 1007735)) (node (node (lf 927837190347636870) (lf 8043555121041219354652) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 516143) (lf 981902374564741206) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 120959433146436) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 51129237020685) (lf 864783495485456424) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291179273090748661770) (lf 14967079004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091621) (lf 8707854095871248138296) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 1035927981128999046) (lf 8043681231726390607918) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933972369477) (lf 91268860657676) (lf 48933972369477) (lf 48933972369477)) (lf 68727597867093) (lf 131954482479120))) (node (node (node (lf 1630343) (lf 819747494782369808) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925142) (lf 1080969471202000960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 945837291514511380) (lf 6241820749) (lf 6241820749)) (lf 1958111)) (node (node (lf 12013756563) (lf 9298023790048298139676) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 14966489108) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 14765654108) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 221207) (lf 8855220876281263800364) (lf 221207) (lf 221207)) (node (lf 51132458639373) (lf 1004411580903374904) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8707809066472044118084) (lf 7449731119) (lf 7449731119)) (lf 3260777)) (node (node (lf 32438747504683) (lf 864793387331960884) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 936849886958518284) (lf 64327135043605) (lf 64327135043605)) (lf 8121147447) (lf 107213927415852))) (node (node (node (lf 13624254603) (lf 900825483422728208) (lf 13624254603) (lf 13624254603)) (node (lf 12953526455) (lf 7896161336625625464904) (lf 12953526455) (lf 12953526455)) (node (lf 138553297895580) (lf 97867943788586) (lf 138553297895580) (lf 138553297895580)) (lf 17249050817)) (node (node (lf 5838921751) (lf 9298113862040845713436) (lf 5838921751) (lf 5838921751)) (node (lf 125357748953282) (lf 1004410480183771174) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751488355205487820872) (lf 134155988795496) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)) (node (node (lf 1826959) (lf 8855337969871575646252) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 1004418178912763974) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 1062963874825601098) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375481)) (node (node (lf 15906218155) (lf 113254932774964) (lf 15906218155) (lf 15906218155)) (node (lf 1098995421161226388) (lf 936859782563315724) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056315) (lf 927848738104918074))) (node (node (node (lf 95118293049483) (lf 6346436651858344083484) (lf 95118293049483) (lf 95118293049483)) (node (lf 16980123835) (lf 981902372551442508) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 129754318340146) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 1269787) (lf 963862685005807656) (lf 1269787) (lf 1269787)) (node (lf 57730333745223) (lf 1062972119015325738) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 7305793459875714990136) (lf 15906726091) (lf 15906726091)) (lf 3342667)) (node (node (lf 15302230184) (lf 954858784151732270) (lf 15302230184) (lf 15302230184)) (node (lf 102158438020455122562727954) (lf 115461539430482) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 1099008059235991640) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 32439284441139) (lf 131949449314356) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 9003074034455920082956) (lf 5973401685) (lf 5973401685)) (lf 70926889492573) (lf 981891934036115520)))) (node (node (node (node (lf 1597587) (lf 116561319755860) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 8855392020763685584954) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 936846588960456724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105595)) (node (node (lf 149535729000462) (lf 783712102170083356) (lf 149535729000462) (lf 149535729000462)) (node (lf 1564847) (lf 14966423564) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 13960265798) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 10537361557) (lf 954855485617045544) (lf 10537361557) (lf 10537361557)) (node (lf 1053962173398212802) (lf 16375513151) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080994218402152620) (lf 8117459212916736180292) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3440993)) (node (node (lf 162731479343142) (lf 7822347324439237607470) (lf 162731479343142) (lf 162731479343142)) (node (lf 64327672045651) (lf 107761535320076) (lf 64327672045651) (lf 64327672045651)) (lf 112434676557187077582389332) (lf 774704902311346204))) (node (node (node (lf 13355901063) (lf 92367030124560) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 9298086860234290741312) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 101166210285606) (lf 6241755165) (lf 6241755165)) (lf 2105473)) (node (node (lf 1220629) (lf 9298059818845317169180) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 1004413777510744084) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 14093582418) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 1319067) (lf 1080958476085526572) (lf 1319067) (lf 1319067)) (node (lf 12249052438445024641036) (lf 122607895248952) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194287) (lf 1098986069003272260) (lf 16175194287) (lf 16175194287)) (lf 3309933)) (node (node (lf 102816082665643) (lf 105558217064500) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206611) (lf 7305793435686459179020) (lf 134705007206611) (lf 134705007206611)) (lf 16577781975) (lf 107214597963828))) (node (node (node (lf 13624369291) (lf 109956263641104) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 8043744296414825070664) (lf 1531963) (lf 1531963)) (node (lf 8657805401) (lf 11409227818) (lf 8657805401) (lf 8657805401)) (lf 3187075)) (node (node (lf 1761431) (lf 1134992876326813724) (lf 1761431) (lf 1761431)) (node (lf 98531217785703672605851654) (lf 1004423674323501094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 8117459203021131530290) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)) (node (node (lf 270365) (lf 94566053675052) (lf 270365) (lf 270365)) (node (lf 8781650092016033906830) (lf 1099000917913403462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 1062960569982320714) (lf 132507192074449) (lf 132507192074449)) (lf 3539321)) (node (node (lf 1433647) (lf 131948912148532) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 8707773006888699510796) (lf 65426915254343) (lf 65426915254343)) (lf 8255266907) (lf 1080971125435793466))) (node (node (node (lf 94568470126730) (lf 7822176177757792567324) (lf 94568470126730) (lf 94568470126730)) (node (lf 12953428125) (lf 1135026961187029068) (lf 12953428125) (lf 12953428125)) (node (lf 1925351) (lf 111063023042616) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 10537361555) (lf 7379517376979811090472) (lf 10537361555) (lf 10537361555)) (node (lf 14027399367) (lf 12819300408) (lf 14027399367) (lf 14027399367)) (node (lf 16846250155) (lf 882806687940509752) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 1368103) (lf 7379517380278345973806) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 1099000918718709842) (lf 133605361361107) (lf 133605361361107)) (lf 16443662515) (lf 107213658325008)) (node (node (lf 63225878470707) (lf 864791189114060854) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901717) (lf 9002758786880050085908) (lf 8120901717) (lf 8120901717)) (lf 14020102025499227553884) (lf 963880284506996808)))) (node (node (node (node (lf 4630683653) (lf 119859854639194) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 7896107289032050409536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 8560090972305744085012) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 5570207763) (lf 85769960456220) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705568800) (lf 122609506287628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 129755660517446) (lf 2007269) (lf 2007269)) (lf 3424553)) (node (node (lf 14832378013) (lf 7822347321140702724136) (lf 14832378013) (lf 14832378013)) (node (lf 8634058124478159274122) (lf 1004411580500721714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7748542345840383574084) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 1384615) (lf 954858786567913518) (lf 1384615) (lf 1384615)) (node (lf 51133264076869) (lf 9395961868) (lf 51133264076869) (lf 51133264076869)) (lf 138554908754148) (lf 107212853313564))) (node (node (node (lf 1646761) (lf 100059182432272) (lf 1646761) (lf 1646761)) (node (lf 66524816023607) (lf 1135012667536113728) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 11140792358) (lf 139103053766869) (lf 139103053766869)) (lf 8658067521)) (node (node (lf 10182981059645083369476) (lf 981870486714155036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55531042086981) (lf 1004423673115541524) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 14764703832) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 1826977) (lf 819749698234925100) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 122609506746436) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 9003056050843736145988) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 1053944579064430763) (lf 981890277923356724) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134704470319253) (lf 882782498684698636) (lf 134704470319253) (lf 134704470319253)) (lf 66528306077785) (lf 117660831105076))) (node (node (node (lf 15944059559947) (lf 109959216431120) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550824091) (lf 1135017065582624840) (lf 12550824091) (lf 12550824091)) (node (lf 1585337443753328672) (lf 8560172049193664806954) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3293443)) (node (node (lf 14429642887) (lf 8855211866882985787432) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489772093634) (lf 1004400584847409194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789388457) (lf 114361155387442) (lf 132506789388457) (lf 132506789388457)) (lf 3211591)) (node (node (lf 1319069) (lf 963864886311043116) (lf 1319069) (lf 1319069)) (node (lf 16107839694) (lf 1004423676739420234) (lf 16107839694) (lf 16107839694)) (node (lf 1153054011731837160) (lf 127557308317784) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3416479)) (node (node (lf 131403384971407) (lf 113257751363636) (lf 131403384971407) (lf 131403384971407)) (node (lf 12617969311018801217558) (lf 1044949472155336716) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 16980599003) (lf 900825483422752832))) (node (node (node (lf 3154255887) (lf 6715389547731715719196) (lf 3154255887) (lf 3154255887)) (node (lf 105565599924380) (lf 954876378753957966) (lf 105565599924380) (lf 105565599924380)) (node (lf 1925315) (lf 120958627840056) (lf 1925315) (lf 1925315)) (lf 3293461)) (node (node (lf 12550627475) (lf 819747499211669544) (lf 12550627475) (lf 12550627475)) (node (lf 15638012101) (lf 14966898758) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930667) (lf 936859785516105784) (lf 68727060930667) (lf 68727060930667)) (lf 3195219)) (node (node (lf 88859811120685952352403462) (lf 7379562416274619760686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 133605092909203) (lf 134155384815704) (lf 133605092909203) (lf 133605092909203)) (lf 16846315699) (lf 107214866432016)) (node (node (lf 102266796662930) (lf 900819986133090358) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133398278219) (lf 107762072190996) (lf 51133398278219) (lf 51133398278219)) (lf 17249050869) (lf 116561319460940))))))
set_option maxRecDepth 524288 in
private def p20935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5e22a8356859f0acc167441588a21052166c2b305990b4615982d085970acc165431f856e0c7a18cc2b706310c5e15b831686a311541a8435588aa0d52118c295046108ce14a823284d30a4c134438985720e221c1c2b907050b9615a82e487db114c1f643eb88a60faa1f4c45307d108b614a822c845f0a5411742e7856a0b9a171c2b505c50b7e15a82de85c30ad4170431b856e0c6a18ec2b706390e1e15c838687cb114c1f243e788a60f9a20ec451083910662288418882f114420b441b88a2106a624c2b51891312e24d8e2287030ae41c04bf788a636a25f9c2951b651a7603289d8854f10d44ec41f583ea0a7624f817283eb27c4722829d0522058c1538dff053a093c5f989e7079e371434e816d049e26b413589b317e230e461a81f51bed2fce6ff8e2517e62fdc62683a51895389614e869d849e26b41468e2513d616cc067821d0d6a1da434e819711e10a7614e88f09c8b3914148816301d20a9a722c8f113e20a764e182890c7e0a72721c01f058d19fe388867f017d1a7e3a9869e9c4b035c71246b78ea61ada720c9ef1c7f14dc2af429d853a1b1c3a9869f032d38f60c58e3b88de05ca71cc599058e1b643a44e37813a37da71acdfb0e9138ce0188c2f031938c624c82d08a1b143428784829a5b04146d041e18c6a07840a84c49807212fc1734c2f8112021400c42c785560b1a613c47502e1309623d801103192fd65fa8391074e0e8c6124bf597ea0e741cc8c2697eb30bc1d78d2c870b0ae41c24bf397e631241d78bf497e70e9c1d18bf29c4f035c7134e2f82ae1c7c088868d8d9e1a32298c5330a62120a716c29501aa08b269bc7170ea31d4c3a84d3182ae10cc22f4bd986460cc45ec4c2b985634dc1c98d309c57186431086089bef0aac00f80bf1bee0b1a1c2c581070938a615c82b3079d389e22985b705ba0faa712c45311fe38742db83ea997b3254608839b19790e1605983849c4707540b84e2189d6010c23681b30e521a9636186a49c3f02a41c34e1d805a063a1c0c45108a60e0270dc4bd097218d20fcc16903f1386615c80a90709385e15c83849c2b035411846e780fe0a3429386471ba6153c354c6e70d51384e03f81da9c2313e402c81c29c1f18e42c885f483d30a5c0f44beb893e05d25eac48b09a52f160f28bc18a7e14ec24143fb87aa0fea161c2ab058506d60b380430369215e42b88b100c6252a350c1c70d412ee65dc8bc517820c8c5f54bc597722f541908bc497af0674117819097ab0c9c5dccbd717aa0cb45dc4e0d8c7617d2705c0d707d134ee19483251a75382600e8e009c0f059c02381b49c0b07440ba4e039bfa16842ba83ca9c03123c16446a18662123c27582ab02ce010c00e81b50d420b2236cc7110db137fe25081729bfb127c2cf4dfb8e2219fa6fcc4970c06167a6fbc6db0d031b0c34045e988ee11e42f448ff897e23fa6fac0b9022137ce1fb845e9be301fc33ac7190e7e19d404b4def8a4e0a3c03f81d89bdb18fc14f4deb8c8e11826f4c56d074e027405f81f90d5e19ea6f3c2b508aa114c1734de5808e06ca357c7590d5d378e059838884370a3410d42a385120a8a6f0c04f0631377e3b486a89baf1c542eec75f0d09176e2ee85db0905353e027831a9a5732cc1918ca097c32f846958dd71a392f866a7832506462f826a7cd4f06622f3a6eec291054d376e09880949bb303cc2044dd786560c8c5dd4dd58a4e153a6e9c52702f2076a1a9c455011a0d4a6e8c04f0639373e2f18377083137360ae82a31b9711846e4c6cb0e371c7438d42a382ba0a8a6e3c5d901ea09626e2c5810166080a6dcc46d1b72142a060c20d075e02740604dc3895e009c16c4dc18a6e158a6dfc365079136f632686089b7717c4199850a9b731ccc3ac87209b6f13a4284467d82be03b232ec6d70cba19f405d4db5858a142c6d8c6d50e6b1d3439a46a19b621a826d9c5bb01c208ba6d8c7590da136be07380e302a136b6248801f075e0b226d5c57f0bce08126d4c5bb01c20fa26d3c7390cf9369609d813903d218a41184da38a6e07a26d0c5df0831367624a816e8acf0adc6ce45618ac2186c2b34d9f89d20c9c2854d9d89f2016418d40a3814a028c0a84d9b8d5e1d643a243538a820d4a0f3c29703cd1a6e22a854106ad1996332869a9b331a64371c7110dc51b9e3b4873a8dbb1d6437346578cae1b7237ac73f0de91bb615986ec9b2f1d643504d95864e323a6c9c0d702a11aee33286ba8e0319743804d9189520b5a396c4d30cb319643964d8f89a6119c2cb4d878926361a36fc6590dbd36362df8ba69b1712840ba4d89892a128424d8d3c9b0f0acc17d82ce8ddb12741e382d083c70a5c0f146618cc21bb234bc7590d2d361625584d29b0712542508bc29b0302646bfc7190a3b1cfc33a40df81b6037c00c45198a3a11c428c40dd81ba036400c40d381a6034400c4d7d8bbe03f420c4d7b80fe025a19cc50700ce0ce247fc039031d19a635e87690eb50a8614482a08ccf149c323807f02b6118438987190cd2199c38586750e7a102404a832b0a99169e05382028b43169c23985a091eb23d41228237048623fa47ac8f513f608e448748f58476091c47a4d79814e15dc1014d779aee340c1988cf09aef0cac1928cfa9ad300c401a815097cb2f945f3832f1ad12f96198832d17c9) (ReplayFast.packedGroup 6 0x391e15081c9012936ee0db81e693cf094c6ee46898bee06b63468764835706ac2b24197832e27640d6889f04f6270c0ae8e251cd6107c211842f0d9627b44f3867701fa057c064812900ba026442441ad82ae10dc0d68e25138506b621b81571b76065c13c826f127226cc03480f102261a0c34485dd0d7a147438a84610c16096c0d681af12e614dc0f3807b012a21220cbc1971c8d3a164ec84351c493a0e07a8408832f36ec32881969d0300b40c64e7f927226cc2ea89d91cfb18f421a85071cf7392c2304ddb9bb6044a73cc1c9054139de24d816e9ceb03f420d4e73897e0b92738c0f3085a174c2044dbb832e186c30b863713de27646dd86010c9e372c4e1889f02ba389413a827d0542108c49c86c913da141439e80fd0a9a106c29285271ccb38444ef8973011a079a6ddc9ef0c6e39944f8476383ce1af46dd46c38d861d8a734c1571cd139be0af80c90251397e0ad80810a4a397c2a64551820e179c20d454b8aa218342a54dcb82ae10dc2308e250e2a270c2ee8dca9cdb191c732c501086a39946f188489ccb1c5438c87470e7a3992733c649054139962fb86110a99065e0cb89d88d4f025c0e4c6770d95065e0cb8e6704f6270c13e893913d6272c0ae864b05421b1435386cb0cee39b44f7884900ce02540e4808100fe13f44ef8e6512e527ae0ae864b05421b2c38d84631c4a0fd41f8842313ce27ac4f6845306e23132736c5050392019c4244e6b8c960a82733c89f11e2227c0cb88491cce2762734cde31bae044a733c15700ca38944e1826f136603c47294e6586b23702712c64b1c49391606a80ec9c831cf42a74dcb84f209bc49c89b300d226b6078811291e310dc4ec4077809e01da153c1131bae11820fac74108c5065e0cb82a713e1065e0cb8e451385065e4f8863d1b9609b44d985d502be07d44788ddd046a093c4d6884902b6118438b87150d3e1d1c0cb819b0bee05e426084cb09fa39044b94e63805601026e5c89f13e2372c4e18287050618fc0aa82a10d9619dc42486cf012e25cc03d8081036e079c2a089de9c2714942a74dcb9b96384a730c4610e831c6c3a04e5f8cf2025a72ec53703cd37962a081e69b97227c4f88de5138610e40aa823513e218fc6e5829e9bcb227c4f88439113e07d46f289f09cb714bc0ed4de5849e26b411a817302da11bc0e58e1d11e218f40ab82e908c2010438b80290d3e078c6f281969cb300bc0204cbd97ea32f272bc1d102d9395604b86790a9d394e08980991ca314743444e4f84d60812726c5d3080d391e4e18e4713e1392e2fb8e498e8e1c5233ac6751bc507d64f881f51386391e1538e4593e218fc0ae8e249c7302044ef46938db21a4a352c6a50d2938c624a81729c4b372c1504e219906314463986a1172900ae014802b02a1385632f869283eb07d4709c1631bb936066c08de29c1304d43944743812a153433cc6790e8538062488e3883eb07d44e1823513e20a9c31f82889be70b6c1f54ded8102025a0fac1f504ee05b26f4c06713b137960bc8972842f2e8c66681c718b107d644f81f502ee27c4478824f135a0a340bc8973109205cc0b681530936125413581cb1c7e26cc0f181e513de03c42ea807b0a3e18ec04b86730cc6085c3924dcd8e7a15326ddc1ad04b536d60598581040907d611a81f5090a05ca6d2c00f019536462fa848d0bed078614b81e09b1f059c7104bd797ae063269dc2ab1b6930ae2448d8e8ccf108c3334bc5852a38523b8c29717891dbe0b48de88edb2fd4615476b8c8637ca3b4c48d1b750a261448dcc8ebf0cac69d475d866238223acc28f1c251d4e1448dec8e9b0aac700473f89da379238ec6510ac51c4609e8da48e1f0ab46c840c1803e03020ecc28f03b106ce0b381b28d9f05646bd42d9855a0b6210ec28d043905f60b2817c82f705940bd417f82ca05fa0edc28f03b50c3e157830e84330a3410c41b182ce06c214fc289053d0a6e144829a858b0aac16242c185560b02164c2ab05910db6158836c85af0ab416b436b85620daa347c6cf0d1d1b3636786cc8d5b1b3c35646798d9e19e209ac71d02691a2e38e868a8d871c7438746778e3a19da005c6c3001519c636186708cbf1c4432f466f8e2219ba39ec73f0e791c163a987048e0f1d4c38347478ebe1d72386c75f0e191c0e3af87028de71d7c37946bf8ebe1afa353c75f0d4d1c963b487248cc71da4331470b8ed21c2a37bc7690ded1af63b486bc8d6b1da435a47398e721d1a384c7390e111ba63a686e88cd71d3433547218eb21c8232ac7590ca91bf63ac86fc8c2b1dc430a47678ed61852394c76f0c291c9e3b686148e4b1d9c30a446d8e4a11b2391c72308d91c86390846c8d2b1ca423646938e4e11b209ac69302691a4634881348d1f1a5409a46638d1e04d2005c6630015197e32f800a8cb7196c00546558caa002a342c15708c21c543af868501e204443ae85d50bea1c4c3b486bd041a0962711c3c305a10966145825884b70a2c12d4311855e0c421b7c2b106dd387e1598e309a5b11446964da188a23682705c4531c15381e15c8e1e9bc7056c6f54de18c960a8a6e8c4ed1c0d373e15b8de09b8f16046f14dc3856e37426d6c2ab1b5936ce1458dc69a9f0adc6a74da9855a370a6d1c4511b9d35f614b8da2989b110c6be41e5852e07920f5c29703d5)) (q (ReplayFast.packedGroup 6 0x1576314855c9e83001c16c4f3d86ca107c79e4f3f8bbe105279ec41507fe0ca45334f3b89e2073c28d4f3989de0c6a79bc5970a02133a79ac5bf099d3cce27c831c9e630114195806a9e5f03f420e4f27808a13a47934f2d89d6071c0da4f2b843e063a794cef906d53c9e195830e9e4b087c1014f2381ae0f9a790c33105893b2e2dd8eca9e3f11c4237834705c6003418d4e078816381a78ec09d017d3c6e00980749e33055473f436f814215bc1b747578d9a1d5a78bc645053d3c5634080be9d3b3a7439f4f1385260a5410084731c0a2a52788c00d00e93c3e1648db10a1104f611a813c96df0e941cd8b6e9e1b026c6fb4eb185260a547584f0b8b8216623b4c4eb0ed13c261ff83109b3f01b42168d9e9db70114187466f8d4619bc7744ac7958e067c76d4f07847a281a71bc3af1c6d3c162e081969e0711f42cf4f01852a0a4412a4eff808601aa752cea509a53bf6275872093e327c435c4eef891208347774efb85b20db477cc7010dc1199e07a85d90ccd3bde24484d30e5e1ce421a85969ddf15b47774ef5801a01ca779c4931c453bc61a385669b87102c6e142e5805e0b92777c5bf074e1662776c49d07820b42103c293052a02cc2c082069dc30a4c14b8ee08cff15b404e867f048202fc71a85989dd715dc10041d5893607540ba4ee9808601b2773c04f00e53b962f585a49dc716fc0cb4ee1809a06f25eac2ed09522f52358c56f01420db233fc1f90cfe1ac276fc2ff059d3b762b68598829715d4703413d829604f40764edb852a0a5c71e4dcb85161754392457f8afe372a10cc5af03de08ec10c45f78baa17da0dcc019185e06e276cc6190c52157a76bc2f117a9179e08385e708313ab631e8eac8393072414f4ed581e2175412c4ed38c7a10942304ed18c963b3a736c15b1cd93b3e0ad84628ecf16cc067821c8d7f1afc3b34ecd884a29d206fc0df07d5344e2d7821c9a23344c68885c31ae9344e2df85c51a25384e2648e129d9703841f64e7b8ba639ea6acc5ad0b95348e5dc875f1a460cc46ac4ec9816202b40a84ec786f2113273ec5d51cf934ce6ab8be7064a34d24b3c5050a02259a46ac435086e108c46a4be597ca34ca467c435086e10bc4674eab819e3aaa735c1af0bb203d4735825b0d7e1b1274dce9b05893b160ae8e6a9d8708dc42646ab8bb21aaa760c08102a627664ec8ebf9afe02520c3c089030e07a275ec0c700313aee1b883e89d73013c03a4def8a8237ba75bc15713b11a2e34581109d6b10e421a88c29d6718846d5822e9b6707bc6d94eb1814e07fa757c0e107d53ab622f8e490be939ee31e8e7a882f0ae415b84169bdf02340f446ab835e37bc355825a9bf315dc6fc4eab8b66086a3a1c3531c22379237dc63b02a6140c031874287c30f8437d4ea98202054250cc5d50ba62862728c0971ca20442753c24d1bba3a8e30c861b1d4506b60d681128d171a2c36046ab8d7e1aaa344c0f10baa1a240894dcd8a06227e31e8de3113e1c643088dcc8d0b10e434241b98372079a6f9c0d71be53a9632c87229d4706040f4814904613a861b88bf69bcb02346f24e9f8ce21b6a74ec65f0d453a6e2698e998cb21b4a748c02b00313a2e2ee81129a5734ac645416f893e05ba733c1bb1ccd3a1624d81748e1b1c3438a4e7f8542044c34586ca9cdb020404a4e6783f600624e1c0f1138503de07b80f90031399606b83ea8d23147434846f98e1a1be2725c0c901d9391e5d08b9706422e6271cc6f7068538961928c929bd30c1c29783429b9715ec31a41d98a5e07626c0c15b1b01364e36589f18e36118a4f7c01d00d927b64f6832f065232224f6cc8f064a32924f5c371083218841f449df80fe02524ecc439139718f423049c38baa096a49cc4531b2521263a386c48b6305640338e468a3f031400c41979092065c4f789f0832f27b44e1864b02b616c413e8939032e277c0408de91c8d065e2d8851f0c9a272c4f689c3032e14d44ec89eb1d1527be4f689c302b63a124e5c15b13da270c712864b0a3e16c44ec843513e209f44f589391396019c1ac8e391c8d27b60ad85b104f609dc1368e7f13e10f8638383e08a3f27bc2d886471b9609ec13a827d138624e40ae8e671c4a1b2420f873d13b21414211854d13da147c29285270bbe03f4732841a9b9727c44f78e6d13b126ce0ae8e2483eb07d42a6497386e2382a44fc6471c96378a3b1c1e303d214ec0e1469d8262391a2d8c849113e276421b8e9113de1a7449c806302a616c46e58e991c4a182c03d8131010201fc4e1811313be25cc13786830a6a1d8c4d94e998b623a444f7864d113e1a7449c806302a6065c04a851d0d9239ac4f389c29d23227c2d886471d213a5e6bf84629d2b377c339469d8d3a2122478c5d9060e102234ec5b104e626cc13c89c3113e23c4325889f01e2055423087150bba1a72749c3791b411a7634e81129d23372c4ec4e8f8ca2279a746c5e708393a2e4e584e10ac9279e0b189e69cd3055c0318de31cd21c64098851d0129376e20e841b06e2113a2d8c89f13e210e431e81571092276403284610e2a1c642ee851d1bb514b62ea80f1051610e431e81570e261c5435e85dd0e8e096c12c8111022617dc2fa8d91008613ac2b6809d00ca14243998d970d5e1c840d981f90b6214b43924e8981aa08ba743c4730405) (q (ReplayFast.packedGroup 6 0x109c06488b48807114c22882f316960f54547842314e110062f88a6c87b302041ebc15b067f3a5c04b430d88a6115425584a9159e312459d42d5839a0284589845308aa0b5459e8b4916860e842df833f159e0f5c1ff830d16820ba4177836f167611e416f43d7959e0534229862b08a22a1c40f83c91b8e2c7411980e914120854596430d895605942df8489055e0ffc5a0838306de0c342b4847307b10cfe5a48b430b7e0e8424482af1526114c228845518922cec25482ef067e0f5c1ff8b410572371c1c1836f163a0c342b4847302d20f663918659092e134a1ebc14d08a618ac2288a87103e0f246e3836f08f203a401f822f1c390cfe229845108aa293452e8a59067e0cf422c8457080610041ec83d71c110b5605081cd1626231c16a85c10b7e03a459b42d5803a122c3fe8f5d0da6196437582d49193114c22a8ad518922d42463cb13118e12ac2548368918f2c4c5bf801d09161ff47ae86d30cb20b542e280e916711ff61d4839f16fd1bae00e848b08a2119c25584a906d21bac1d483c91eba2a1c36b84251ec91bae00e845308aa0e0c1c58f5d0dae1ce42cb85f10dd631247a98b548dd73d4c56c436988a6115456d8c4916ad0b56197801d09160aac229845105aa2d8c5bf839f1eba1b4436e83690dd60ae46e38383165605a43908a75061b115418684270192231a375c45107922ddc1ff8a8686df114c2288f5686d3114c22884690ad23c247ab8b7685ab0074245845107523d7436b873905aa0f245438425084e165c54688cd0ad215b42b5827515ce2c9216ac3a90916114c22880a9071215a423985970be205cc0ba81931dae074c5be41cd81422c4c229845116be2e0c2448367039a0e2c16a8369168a0c9416486d30cb20dbc5b980a916f20e242df8ed70cc311cc24bc19302e50dbe5af80a1039a36fc1b4cb1317063de45b98b790b7e125c229845108aa2a3c540830714e10b561c583670002000c00e8b451ef23dfc5b98b7916a615ac1ea82ef1df507360e6801d168a128416582fd16d107365c1838316e615ac589848916be01141b781cd1c3e2d141cc832508a6114422a8a6514ce29841648369061a0b54368436f87062dcc5c0832b17062c4c5bc83910b7e29aa0e6c16715da126c0e6817486cf114c22a84ab09522b5c6248b5281432c4c050836f0dda1984375836716890b5636e82af05aa0c3a1b3c325003a2c4c245838116e60114157845308a211544648a6514ce29843fe82c906ce0da418686d105ab1954390802105aa3cea464c38116e60e3c5bc46eb8cc21894464848b12a61bac1c0839f16e11bae19483811b3e1bac5ba4953872a3cf2464c329070218942288b4107fe3cf4218843314ee22fc13e8bea8dd7114453384250c0629b2330c38116b62d7c59e8395065e11447c88a6712a610942138a6d04fa22ea24bc3d51efe2d4a1b7c38100ba04fc0a38451157e2adc0948abb07fe0dbc464838d15790dbe55b8abf07022aec31284331e790286557838b00ba2c4c0a78147078e0efc24b805b15be3d4c7c781c709d602846fc8257036a1a843518b41167a2d143308f08814313ac243804302ce0efc1e3838b161e0ccc1b78b5b167a2c842b7801d05921b4436d86fd01410dbe6cf8b4107fe3c24375870106de2c726cfc333003a0b2436886db0daa1b7433887351b3d3cee2518de716a502861df8b5b05622d741c580a106da002c1ea802116960ad475e4df98aee2b9e053820495bf2b8c5738ae915da122c00e832507fe3df436886db0daa1b7437e86710e6a0dbc6cf8adf1bf22bba24bc3bf078e0e2c2298451092e3e3c7c98b4316822cf45a283ff0ebe3cea7c9cb0f05561d7436a87350db619c436886dd0662007458984871602367e02284e90622367c7c8c1c517d5367e0228d9e9f1f114c2288b6117022df45ba8b47064a0ffc79dca6f07e629d224bc4970c063cea7c6c1a502e51d367748e9f0e993e2e22884551b9d1c9e2e387510e4d1ba6302844685af009c25782d68cb7196c3748f269f1334dc2e64251833e09427c3c1d117d53e160178de69f070eec1c04f7f88a611547bf4f81913a109c4ea4f7f805e0bd41704f7d864a0b227bdc2fd059d3de61de83829eef074c0ba4769838e1da27bac45308a2115418c831700263dce23e83889e2b3c5436d4f7183e61c827b7c5eb0b3d3db6228845500b213e418f4f6b8c0a112a1eec57704090f6e1ee83db067e0cf47044f4d88a611547a64f6988a2115418b847105a13d9e30684609ecb1ce42cb4f6384ba0a027b0c45308a23d527afc45308a2115416f82e108ee003418f4f5d865e0b2271ac0bf0b3738d42cd41d9810607627adc45308a229bc2128a72893312641674f598c9214940ac8e419c820a7a3a0c7410a9d1afe2ec86bf1b65390672086c89093057432585d3084a1d4c42485f49eaf02a41c4472f8e721cba1c1c45308a20e0a1c0c57507010e0e05483829eab0ae46e34e7783a639da7a9c1d31d093d4622884551e9f13bc18b4f4d85d239fe01782e08bf318f42fc469d887a01940a9863b0d3a39fa787c4e91c8f123c78749ed93da391a739c0391ce53d2e1ac83548ed710c42c7876b1e9334dc2e5425184a208c2268ce9909a13d1e178848b1e8b17140ca84d282f7009c0bd4f09808a0ca47844f4384ae0812259c4b305c5) (ReplayFast.packedGroup 6 0xccc18f849f01423db455584eb038e2c4c22b84871ed22acc00e8447087634ec2b48ee4863f2c4c0da848701423db4228845512a60c7c52683c5089611a4571830d1682059c0e384eb05621c8c6c786df03ae0c6418b800d08ee379c59d82ef07aa36a4567819f031911a658980a1036a254c18f844b078a29347b6846908d60e3c574446b9eda2a042358af088db13fc267446b890e007419882f1058a1b5c39c84510b7e165c2f58125089911a658981b5090e007419880a112a60c7c1e282f1058a1b5439a86db0ce21b446cb82ab0896107c22881670086071c2758a091e5a01ac69d8ee90a121c841458257143203c40a985470a92129c088868d0c29112e1e28a4d090e3db423485690896007419882f1058a1b446cb846b0ad615bc5408b2b15e2029c7a18f2c88d7121c00e83311eda2ba402181c7080b34ec2f58404878b29341e28b710ad62a045bf444b949a2d042b58a8116910f165a18f6d15d60aac526848702ce13ac5b88a8116fe0e643ae86d10e4212ac25488c886df13ac0e3804306620074225431f92a62c4c7b68ad5063e2bac571801d15da0ccc243845308aa0bc41cf82c50dae1b4c39c865906de0e54578829d032611b45ea84ab15ca312456243958be2165a1b7cae3003a2bb4199848708ce15a4236836f03262ba414e856b16350c7e56a89531626121c0b3831f08d6119c2b4836f0ed22c6c14e8193072a2d0c5a083c50e56134c17482ef1ebe2cea1cac56906de119c243801d066211b45b8856f164e37e45bc839504ae1a82236c2f11dae3a64162431f95aa254c58984870c4a187418f860908da12943758366894b0aac275816708761c845c18b790da20e8c3ae446d89d6071c0b38487061a2d145a483330be2208c6dc431f89d6059c243829d03260c7c1b7846d16820c3433582b1078a3d7c39582e909a511b627581c70086121c00e833115b2129425384ab09520d9c46482f1073e0b1469d86a10da21b6c2f785ed0516365c338861503663bfc3568758863f064c2758167090e3db4319862f029e0534315845108aa11e423e85750aee0c7c0068de70cd62b6425584a908d92b6615584eb02ce121c391843b0cb23b5c5bc466b96820c345a18b3b05621c8c177872c88db2b440f38bd688770cc400e82ab09d6071c0b3846d0e4236e433586d11dd210ec3ae476989d6059c2438ad905561da41b38b73073215ac349875c95b313ac0e38167090e2d041868ad916892b564a98ad495b30ac419985f10ad636e256bc4eb038e0cc400e84871a760b1436d867108723ba256acf6d16262b542df8aeb16862de43b4c2ab07521da46d8875c95ab3db45898ad515d62d0c5bf81c7003a0cc456b82e905da3d7c5a84ad789d6121c69d8a090bd615a46fe4ad59626121c7b68ad715da2d145c181c709d6007419882f1093e34ec56a8f6e95af2c4c2e28f6d16360a7456b81a515c12b5e14e8ad717d6071424f83331626121c0b384eb15aa0dbc2d1859f071617ac28587330e6e1b641608b41061a0ac41e24ad79626171417482ef05e23d7c0d28cee95ab15a457e801d05e228262758167090e0aac16286d10daa1c8439a84c30a11254e2508f7b1605139e2c98a8a836b02845898ac11eea2dd40da848b15aa2d1a0dacb1301422b047ba8b751eda2bbc4a98a0908a2115418b84e708e22b545a3801d036a1b4416282c7065e0e645c08a81170906d60b381b5038a05d256ac45108aa0c64006831708ee379c5aa84711626254c50486250c3a3da43768e2307162e143048b811bfe2df42b581930b7e0f5477b8f5a9527004c0654a0988a6115425584a9152506d61588d970e4206d42b7856b04ae2ca46fc8b8492a70ba47af8b5505de2df2223cf4d05da2ad21e2c4eb1b2e1c84796856f0ad6095c58e8df9169102860508aaf078a111c00e8afc888f0f0c55b43c5878a3d4c58a440588a2111c226838b02160b2474f806c878b2abc0508b13080a254c1e28b1a92a7121c5808b1b17d6071455b895315fa28245864ab789420b424a9c32b09d20114225c4510db61b54338844a880b101455780a108a2049422444058b0a2c4c24380a1155e29341c583c3156e10140e28afd16022c3458389530b7e0bc42b586d70da605b439c86590326165c28184d6956f13a458044059602028455783c31626293420f8afd065601142c2848712a61b4436d86dd0ce22c1c79383111e6201b4202808102a63942225c73500da142c08585eb08952aa622a835e95272d546248ad89503049422883c51ed513c627881c2949b0ee41c1495392a6282619282f10589254e5a18b5d16fe2dc41cc8f7c919b3a7c16248c782d21c842b7856d15760edc56146e985fa100a22cc45107821ba2201c45506b9073622b83c115862af42b585bf1d49028602e813f028e02840e68abf156e04a4201445788a6115425584a91552312455a440386522b0c5898abd0b7e1ff422c439785de3dfc55a42d5884e22d20e6c0a1039a0b541cb840306523de42288457118e23341ff838d150d23365bb83a114d5231e22c80c90ffb109c461445988a229d222bc32908a22dc41ff8a748807028458980e9080617042df8b3688072dfc2e28b38872f2c4c5b183970b7e2d721cbcb631ef22d6c1cb8b1316ba3de45ad8b590806115c1778f7f1695115e2288a5d14a6)))) (q (q (ReplayFast.packedGroup 6 0x1fe640d83f10ff1150e23885429df709a41414ef789e60c6a6fec5771bf93bb6025804902a100ce01982e29dcb07bc7554edf886e245a76bc05502a13abe25b8aea9b8f0fdc6e34ea98e220f3a753c435084a2752704c5910c8638222c1c1790ecd0dee1bd85829d4b11e423e85429b4710fc6d14e9f886e255274bc1411b413826704845e8d17372c2ea875b0be914f676a80f10d1514e629e85389d0f08dc59b4e7b85720ad41f2471185721604241424d849a3a9c0c087108f5f1ebc241495f87f20fc44af4e51898e133446f4e4385ee39921b9c3731c1538de04781509c5f16443218e2e9b8f190c2c9842f1b8d24962c98591124938be22d8e098e2e1c543a887470b96183c70743e187c211726f4c333177d375e02881c0939b297c52a85931399374e53d859313b51be647886f915a90b4e04180cf05a516ce2ca8196868b16442c788ec85a70b4c2d983449b8f3d2422d4dbf9b6a0f3a6cfc4431ce9364e1ae85609b1f3afc2304d778c86118a6b7c0651109358e009800f011d357e07082329ab710cc22e46bf851a1afa6aace2f08c134ee321892887c3375c2f7434587c20d1269bc3f91abd33be0ab89ac989b191c2314bad9aee2ed45d5832317593126070823097df365c565417b895e05ea10ec6b504392d6e0578b5a97af05543a94bd586e2179a342c63d0d092e16171808903c52e0e425823b10812e0601a818e96f303940a84b7394d2140c5364b698c862c7a5b1c0390319089601a822496bf16447a4846289cf1644273476382861d8c0f14b5d820e03f41424b5b84be08125a9c1ef0435252631c85910b9524ee49d893f046e25225a8c12100f116362c686928dc71a643718da8844b08940c74b3782ba2cda3b1c26300aa1d8a5a5c263038524ee11d824512752d160ae8b1e967709bc1024b3982ba0fe459bc64b1b263782596c54106bd2ca62e08d6e964b06940b64b21824e01e258fc3f9163b3e2423144b38b5e173217cc2f9005e12ca57fcd3708c52bc66a08d5b064a2fba577c04d00e92bb61068e3695d700bc17144d189a20b12574c09d08d52b963a785ca8cff083c33f4ae3838e363a570c48f1a752b7e2448f0a872b12341ca476b8c721daa56dc3231e1d2b662128e7a8edf08343b74a6f891e29ba356c15b0d5918ae213862a88b3122c22c4ad789563d1a56ac0831bd123c607a88f0851f0a3c6e94acb838e2b2a569c6511bb90e061c5838095a314d47a5475d85561d7239fc1670e7d048e05b812282970efc0a54acf88a23132566c281050e03ec1344acb808613ac0d94ac988160c72562c12501952afe05180ca95770f1c24e82f505952ad62dd8eae9563124c76f4aab89260b3a3b5c3f70ed5254e2208952843716bc10d4a81809a01240f3495386e2254a537c323058128660d48d9c941335546b383ff1ac5254e07e841889c711ec23a84e291a300dc17048c9828204e409448c7896e0b8a411c03302a10d0604083408ed306a471846eb8afe0812251c3f309451a9e04086a68a7314e424146ad80fe3afc6f142898c960a22208c05708220c72346c04d038519ae30d86230c1118ce2288ea88727108c6f1438187260e9c1d28b4907022d02315c0f30bdd18960ab81108bdf055c08945ed84f205b2251c6431ab111ae2b681f888b30bb47214447893a116422344698896115e2298451086e109c537444b88a6114445e842311a1111e7bd8b688877093c076438d843e2b221b4c19f00810d9e05380ca863f2bfc22a845318922b22186c20f1e09053e26084a31f0a06d425584a9061a128c568819f02e6087c2398369041e0834225814f063d087e0cf829c829f18bc0a78ad1043e080c100800f04ba079c0c8431f88a61154235430d895212ac46484ab09520c342238368861b0d9c25484ab08ca114c228838d08d20c7c1c083bb0aea115c186838905e23c321c6c38d0bda12a42558f7f15a206846ff438d861a0bc41b385ed0876119404f8df686cf12a4255838b06ce0da41c0838d08d20e3c1864367895212ac1c883a1074e11a41b38a4d155d0e361c584a909560e04234838d1dda0d9a2f6c4c10adf06d4252c14d027e02dc076446b963e3124565446988a611545698c49169d111e25484ab088d112e2298455165e312456644479dc6232221dc0e9155d101609080ca878b195c7a0439788a6115473f438387aa2a3a18fc3bf070506d65578123836a0c7c091836f83a201e218fc0a1152d0bce0b384871df906d605086250c3a06d41798609093e381454b42f3955e028454b861d03a2048472b89e7050d07360538e8702e906d605081d5152d02860508f51063e2af418f81b501422c4c312861d05e62b0c2df81cd157e182419985f114f507365618f6d155613ac0b38457090e0adc1b783c5076a0e5c55d82b1039a064c6ff43c58716114c2288ab3079e0aac3ae8dc70da2231c558436f9eda2aac2438f6915660074223836f07460b1a179c0a11eda0c7c5558b13036a121c17983b715760f147b48ab3003a111c1c7836f058d0f167b68aab09d6071c021848707822acc00e8331088e10121dbc3b707010bce18f81b501423db45558b13157e0bcc55d838107762acc2238ad685e706d418f8abf0666017409f81470252127c1b283c507962ae42298451059e0bcc55a83d514de109c45e43c5836a) (q (ReplayFast.packedGroup 6 0x109c23047238482268a381c15b1aed1bfe3268e3e8dfb03545c041f98ada082c0fc46df8b76357a337c66f1e59124e6688ba7038e316a1e1c4ab1e890b6619882d918c90ef66b78838876b35a46f2831886db014c1a4831885b30ccc37e82d906da0b341da8ab1183d0ed616783c3092633aa1b6c2d90dfe1bf419982cd076a0db41e182ef19d10ed62438c1d07820ed46108c1b18320bbc004436d890e1bb416683c3077a33b4674800919cd0b6637f86fd06560ccc17482fd19c2305c66c8e2307861bb4779848508e633946718e0719ba337c004c3d509520ab42df83910ad60db4004800705b21b8432b86df0e721cac391846d0b2d1bfe37e832b06661c0c17e833306561bf437f8703982a304c3818ce11592305a609cc131592335a60accdb182a2b261e182cc8e073c7c16746fd9f2a0bf47ca86fd0dff0bd466a46fd956e0e2c38183b515923e546e986fd05fa337237ec2e9013e0db417e8cde86db15ac254848d07aa16fc1b686ff0dfa19643a28f369ba72ac417e8ce295932adc38183c118e11c0e19984a10e051c362388f7a8e073dec67041e9830207a2203c157084e37ac38684068297102c0a5445f803e3c52096c20b032d02661e88ac9079d024e049812d01310ece22f83b30e061c52216c63f01e610b478c440988c21c342044d95864636520dec1bd00a23b5a479c2491bc11d660bc807f0a4e1d6474a8096868b0d144794d759cb616cc6e94b1f8fce0062548c6291e9608c24b3c48f091612446ba474f8a0a141c545452f92ce258c2838a9089cb11ec23a84e4899b11fc23a851285a714c42af421d8a5e0b4a095c3f90c861334120817909662c7c3a7812b04393e7e0bc8c369f3b22ec21c8a6c83f312ac10a819509a61cac34b86af02fa001c0fc465582ce010c32a4e1582ca3852359c4a11ef50846180835c825f08ec0f785d50b2204bc35982108d6b19442af412f8d6a1af40974dc99f1e3724798453f852e14fc31a4101820a04027cdc053063506b60d685f49f3319342ce4e8d85a20c0a3abc7570b912b4616d8ad08203040400c45e58bbe1072083c1071d19178e2f185e509053e5e02b831c95bf083c56f404d809a00627cac4a1059d3e4e0548018862313a41884f3382e611bc74046a582ce1a921b4c02d06d135a602c8f32897f00e425f41919ad206426b7c0671add12fe25f82e28b6f16dc1f54d0d8a6e35f468681e4939b15fc10049c7939a16cc4e3859114a516ce2c785b28afb3324652832b174115e62be85790c69396e53689d10b2229aa6cec08503cd343604281c28ae7069c6ce45718ae615c431a411382a6018c08945a5893e1692684c5e104d1020e0418e5a839305640e44cf79a1234341cc8cf68393072404b4f8f8c8e3b3a354c31506ad0a3e264864100fe3754354828e9f0b0bdc72c45c78c823b3c38b87190ea21cf42e3859b8c26153a060c491018215b42cd474d86621d3279dccc519960e7c64a492192422442492c9251e753df60d28dfe9e93031414b8c2f02a203e428f4f47803230bc01681e89e77065c491859512550a860ac82a0986330c47a48f46806711e401943ad875a323c66583af181532e60208029005e0d52490c923098e24822edccb919220e6c60644df8c46185c2af44db8c823cea061c0d5046502f626d84df0bb5000e06180030179341667982f11a0939ae0ae8e6a9b3f177c6cf43738b6a0dca624c5bb18912d8e25f8b629ebf320463982ed18e9293e5278f5f07de29627aecf5d1efa3dbe7b78a309efb08f41248a049edf09044fb47418e823132463c34b118d3db66418c7306622e525d7cd07175e0cc46794f6b8c86117a3fec7fd14e93d9675685c30b8a333a7afc3f7149f294c1f98a4e98633d1c1d183a518212fd634f86c689e713cc18b476d8eda2fd41d2838f18613d2e0168f4a979f0c845e74e61865e322a1d6c3ad18220ea45ff43ad875a0eac64a48fb847e23ea25cc4b903151a9627686a50e7d15363238e610a99250e14489429ebb246c485823f11f13ce626684cb151134b66968f389eaf18c43178ec91c2d38560138e149e9b027c1cd8df69e9712e40c64f49998a0ebc6044f47992a32341d38bfe9e8713a462a4f41803e0ebc7004c9d9e823d0c64e82eb19213d0e17782f1190d3d0664d8c8d05da330279ecc8b192e0bb465847418c8e1d0279dcc4d098e1d02312c0f3084e1892798c649053d3c9e21b8ba09d5b31f466085c1198907d632381f49d53057432584631b923b12692c0b3079d2d7e75d844c95ff0404754437786ee113a251c64316bd086e32183f315fe128a097c21b025e0962691c43f0c110a9e0ad82a69773163c1fb84311d591d7e5dc8d230ebe0ccc1978d248d8718fc47886c30bed39267248e0e854f019421b82a692931d5c4a44f0f804e05f2761c9c5047627f258ec6430b5a0fcc58e4ebf85b62ad24b4c245047e25a25c1cebf08b925e611b8978907f20fc5c18854907f3b0c122823f107d3b0e76181969e1b00cc1f64f0b82b62da25a2c64516893c2600a807287c303c41f041bb8376016a6dfc3dd1b7d3c162138a2c896f12dc1734c29864a30a277ec50115b13aa620e841b06f2113a73dc0130409150e237854281bf39ec06f47f98aee3aa23fbc7f907f20fcc3fb4a01848a28024c6c3f907e62632469c3f111a5) (ReplayFast.packedGroup 6 0x9ac008847b056e0ae4109828d019a03bc07980f10faa1f6c3e7841d0b9e185c31187b90fb2279c31c85af1c1e08ec2c8818f0ec21d6c0f287510e4a073c2e48525098238fc3eb40cd84d6054c066871f0222033c75b84ac8223120423a859f051a198c09a86830d721b040fb87b91bea04443e880b71c5107de0fb87c1104a08ec5a941f78eca0a346bb81d7055217544d689c31daa07bc0fb87bd032e18e42d785f71b2218542958ae2819b0a3413581530d1e033406784ad08b61efc3e9812f103512b66ac881c88b70ad415c83e680e30cf4038845b00ca1eaa22dcd770f5a3b043d84071984e3a3c19e8063021600540388d7708ea11fc28a845b174a140c267445b80c6202c76088208853042c22643998732105e23a8174873309e415e433d867a1dd41cc845b04d61dfc342877a87330e643c78651067a005423f84170386397409d8ddd0852181c14244298ae638fa20bc4170e2a0cf43ba826f1d6e1e4a20bc33d0eea1de415c82b7020e1e34079841687331e44323841f067a1dd40ab8d770f0e118438d8525056a0ae4214877f05160e643bc84ad0e5216bc2d6877d1d961e2a256c5d508b709e43c9439988521dfc323841f067a1dd40ab84610e2a17741cc8cee88530cf43ba826b0ef20ae415b81070f1a03cc323841f02ae118438a84178bba107c2f7839980d21e1219ec41f067a1e4413d826d082e1e4a19ec7910ef60ad415c8ecb0f1616b41f98643049a1ddc1238cfd0f1e13247c4845a857f0af415f839919fa1df421487910b5e190c6bb87870902005c15a82b704f60d0c3ba878d084e2cec137877b0efe07bc35f8cd7067a336a214c7930f2211d420b826b02e9105e3be877f025e1dea1ccc429073200fc27243998f2210a43c78399099200fc3bb43998f2212b43c4848108ea0acc15c84171aca34e41cc85a31ae512b63c786411aee1e1c29282b305720f242c284ad1ab21e2a256c2b705720fcc2d68a0916f61c9c256878c885335dc3c884e30f1e1e0c26383611a6d105e21984210eea105c3c642bf857a0afc13d84cd0851133e2828808899b120423a82b30572167c1e4442984ee105c13d848108ea167400a847f05660adc03a851b0ffe1d7c4018809100e10a42c78cca857f0af400a8073057d12b62e7841486870adc15c8f3e857f0afc1a0c47502e50afe6bb82b3056e0afc1a0834308ea005423f85170a3609bc0e18d0d1cba04ec0d08ad286870afc13c83431d1e13321a1cd7705660adc1a0c75f100a14dc328871d1c7e13841ae43399d6e1a1429642bf85660adc15f833906821d7c13c880886830ce42a2827909990ce62a2847508fe145c15982b70ebe202419ac64f13cd0afe2a28d7708ea11fc15982b70bd60afc28a875f0f561fec3cf80810a4a1bea15fc5eb0a8a0acc15b826b099a1d7c3e6879f0d0a1eea15ec7811aee1fa43f3848108ea0acc15a82b70572056c72d841f06721fbc08387cb057a0afc3fa863d0baa118438a85dd0e8e0cd419e87f3066e1e7422087eb0b3a163c2f983231a350cde03289ac866b396c20f878102b60afc3fa863d08c21c4c15c82b706721fbc08387cb1b961fcc15a8dea857f0ae419c87ef1cb6107c3c0815b1aee1fa43f38081159e1e7403287f30c86363a15ec3390fde396c20f878102b635dc3f487e70102005415b82b90de20af419b82bf0c1a18f41a187f50dee2b3c21f871300e61fac22e838f17a10afe3c08d770fd2396c20f808102b6363c15ecd770fd21e0404087e702b6396c20f86f106721fbc695877305660adc15c805d00ca1e746cf84411e5e1fd43f585cf0c2e18f423087130e2a1bdc3a38341068612b429482bd09fa397c5f042bd8a8a0aa415b82b9066a17cc15e82bf0732163c2c587211aa635243958559099e3542378c6f10dea1bdc38c8f6706850ce66bb87e90fce0c1c72d841f0f02056c0408e9508c21c4c38a86f70e1639b4379834311e21ea419c86110f961fd46ec82750f393a5632187f29cdb35dc3f483070dee1c2c1a188f10c221f2c6ec82710f39397e1088e3e9cb735dc3f487e7002a0adc4f68073082e1fbc211830719491fb61f98d590fd927b615982b713d938de20b87ee9c470fe43f9462b8c561fba703c0651b1d34ae3f387811aee1fa43f882b3056e0d7c3238e5f09fa34aa26dc3f909b537ae2d485ad1cca1fb26bbc5411aed374e08387ee9aef0ad415b808d06ad35be15a82b71abf14d41ab4d59856a0ae479143518a6a0d4220bc0fd082d1ffe15982b70ebe1ffa0ecce6d1d2a076234dc08d0d350f761ee8db5015e368267fc20d1ab133f60b18651049e37725afc3f907ea28ea5aece731bde39fa2f4cb5f089d099e5ae82670bd133d61228b36922b12ec2dd82e4825716bc09541bb820606ea480c901025e2452676c4271aa92c2e58582f115f533ae29a8eae99d33bb471b4ce78c32377266fcdef1dee337a672c4711e051b7e36f8ce381662fda670c32319fd337e2b381e496532ca46b54cdd82be3d240764cd9827603b266accf5072233f2610c1cb1649307e01f829c809b00bc15a804c983b069414e4c1b889e113460cc40b079d305e763844e982b004c047483187ee28a21bfc3f314550b7615a82dd01b60fa41bf8482905f20c411f882e982714d425b4ac9996a32b41d18c8a880f03cc203483982ae))) (q (ReplayFast.packedGroup 6 0x14b60088f928a5700442f142d380220b4a080c011020114a60088f4681ef004407b40bd802202f2292c0111e91147e0088e668a2f004429c41b9802206e228ac0110a3d144e0088ebc8a1b00445e0450580223a42279c0111c6513a6008850c89cb004429844e380221dc206ec01101b9034e00880d28033004400c44838022120a1dac567076a13cc6ce447f88e611fa270c5df1a45133e0ae8dc8899b0fc410e426981fe09a20f4c53703d112d60ac8f30895b067c7994481802230ba23fc4790ff111ee11a8f6481eb03d4355447599a60b645d4446d81fa1104737445d9a1209fa22dc0810391112621c89b286230564188443d8492132419b442b8baa10ac1838e8287d70bdc1f5442980ba024a20bc64503910ae615c8ed084d307ec13441a3896a068c70e43e1803e124433f43db922a2f121e9c165095611b439043c9803e0f221e5c01f013e0f2632e82c68733192c0e44351895e38521a1c157086e381a1a0c0110292021c0458f9301d90cf65cc8c89066232a219bc6491c810c463538f30861f124416342bf80ce025215ccd7f0d9d0ace6648d95194907d65788bd91a4e0cac5e341d9847e2ce2083c5350abd01c61228de080d7339c5e240179bf61a62008c06b1ab207d40ec8107090211d415982b907de0fcc40b87f70f460f241e580b7032e167c1a1881f0c4a177436280111bc2090c01f87a680231a1c35b80110c9e279c00880710f6a120400b87a7184a0af43e380d5049e2cec11642bd8472160a0fac1d90f420afc40881570572041c15983cb016e0f2424084751036167c3218343103203cc67641d983b207d418741d9820e0acc15c81d8856f31cc63b83231905041e15b8f09020d0ade0938106856b33541d1838f1a150aa60a080ec83eb0fbc1f98816839f18fc0e44107820e0f4c3fb8107056e0aa423a847f039e181c28941cf820e0fcc1f782b7083e0acc15a81cf06060d6415e8157102e20343c8808100ca363c0fa863d060e209421f881e857b041c15b82a907e60fbc27e88170f221e8c0ad84450882209456c881e839f041c1f983ef056e0aa427e841f090211d423f847b0ab2205c0e78791101a0af403280670f461ebc222844104ee209440f827100221b0c3ec42bd856a0ae45ed83d517950ade08383f3100d0aa615982b505720af419b82a906560adc5de42bd856a0ae418882bd064a2f8c1ea8bcc856f0f545db42a985660ad415b82b905510cde198832303e90c4615982b5057234bc1ea8d1883eb0ad415b82b917920f545e841079ab20c3c24084750622206c08387a1024a07d2083c81d0c720adc15c8429020e1f4c40080f1054e1e2a188c41f05660ae43028445087e0f3c3d08819016e055c0798d550c86206a187c811057f0fdc40d42bd856a0adc15c8d5307aa350a154cd1f07aa3452146c1530a7907d62cf8e2880d701ac0e2841680d70acc646806b056e328a035c06b08ea3dda035c06b091e122c146406b85660ad4661806b068206a464e406b89d207d40228325003a11d41628ae10da21b6c36a86570dba19c439a830f062201ac0368db70ba603cc0a9863b02e60ad415c819f193632dc5848c3f07b636a2146c7691ad507d623a8e05173d076606483ca835f056c5c141119a660444690832b177d0446191833117a503361e78605079502462578f0e802b019c049401182221fd40d783430fde033402e807101221fc43d98781002e004400a86ad08462c7a0d7c0cd00ba02443f8878100e21ecc20f86ac819b02443f8878100e21ecc066841f0d5a1e0408887f5057207643f78acf035d07663c081d907fa01c43d980910fe21e0408887f50fce112433382750f95076608887f5088a06be3f380650f3903363c0815b00e21ecc04887f10a4e033427e81f50fda1fca048c0170022005458f81110fea01c43d9878100fe0a3420f815b035e1fa46b781cf06b2050c3f08e2308ba1c6428e82a903b21fac222879d00ca0242154c2b7057217920ecc38b089204443fa847504fa05d20d7c781051a107c08887f500e21ecc0d781d90fde1be413987ca83b304443fa815b083e005c15982b70572041c567843f0f961e743f580650c0a2b143b683e0835f1e040ad80710f660adc15c87a900ce277c0ec8673035e1bdc3e58ad51ba50a364f681110fea0054039827d00e90446088863d0f02056c23087190a3a01c46bd87b2822304443ce841f084a38da0e7c2b5056e0d42088c11109fa1f9c21e82b7057218f40ab878100ca1a2423087cb0e2a041c2ee862a8223055c31e87e7087a042c2f5801505660adc15c878100e61d7c230844d0e2a041c2ee83370f95033615982b70ebe1f9a038c2bd057e01c40668111039d089e0ad8674839f11d40e7817283ef0c041b041cf84a61e6420f8475039e1e9413c8174839f0ae40b18ddd0c321e8c11d8e2f07e6382c3d041ad8c8206b2066c071019a0af20d6c0810a4a132472a40cd8222033209ac227031d044613b8416819f056c2a640cd88ea1e6c126817280e30af415f839900e209ac19e8d77019a020440787cf019e1ef4097880c819b01c4135833d083e0334067c153083e120400b8205019e03bc3e387c90f6e1f0c31c85910baa06b403287c481df058c12780d519ce08ba067c017056e0ae407780f301e21f543e1841d049e035475940cd9aee) (q (ReplayFast.packedGroup 6 0xc1e0508abe85f302846d742eb814215fa15dc0a11d910ac605085048057028401541e181420782108c0a11c35028e05080a2836b028431a4151814205420a7c15f119203b201bc0a1006e0b8a09fc4890b321cbc269412391aa0d6a050c0a102460ba40a7412381420c24091821116ce0c04589848b027e2dc47a681b4827f028409f8b0f149a2af4184813f161e0edc7b08b7f05e62c9a108c0a1029f100c5b340a1856208440a780a107aa2d940a7830905d604fc58783b7149a3d845b68b2305e62ae2158cb13029e02841ea8309057604fc58781b50702116436d86d30d02196415883b7071a307456b8b3485630c2415d81b50702007c589812305622ddc7b08f1d16550ac60918ee2829f0c241588b1305e2122c18f82f9169a053c55481b50a8a007c16386d30cb22b5c1e68b2f183a2d5a17cc2b116260c2424582f1072e0bdc29881b48563115417c8b4d04231154108414f86120aec09f8b0f07220e3c2b740a186120bac22383070142053c158830116b22ae47a88531091e2daa158c30905d6048c22989c8829f0c24175812308a60ac44e480e9007e0c0459985c3053a2db2050cb13029e2abc05080e9078a171415843c596623e2c54c414f8612122c0a782eb0576048c1c084591bee0f1436844478246114c22a89dc860f0c1c091845313a50c1e091845308a20c1c4f4430986122ac42238123162618ac3748ee316d918ae18486e916cd0c265a1812306120fe40cb43098612048c22982b10c4b0fcc4e443098612111c5a481231dc62c4a30ec3f1150915be1db8b4e8a63048c09f8b0f1e9a2d941db8f6116da0bcc59144a587e627821c8c13f161e0e041c88b4915860e3c5268b7687230e0409f8b0f07460e445598a4d1681112e1f9819685e7124457642b18246065a0fbc56d042a2ba46cd8ade824712942258aaf0a62048c229845116362c3457a83a71eaa2c1c158856b034a1da46108dff1cae39dc5898afd152e2c5419881f7029e0bcc56e41f78da207dc57e4531983a1292223c44715f912962988af88247048c2b784a488bf0bbc22f456f8246083460e8b1a888f04fc2234123955e1da409145318ed208d42b74499838e1d32234c9bf084a27120b4c09d02d1117e1ea83831df21ac2225c1a702450f360a78f3487070f546d4430b87f20fcc52d40c1841a03020fbc48b003e0b220b4c45f1b5905361248f06828f05741f985ad0a6104fe09f814708a205341c1827903561ff40b4830b08d1053609f814708a209dc13e814d1eb607dc1e6830b87e633d20d5cf05115104fe0b6844b027e0c2c01f862f0c3a11541ae81ab166510867888040879b3b3453d414d945a1094519413f829a04fc11a842104f6392c1e64457801a0102210c14708a2115c24c8625084228a41228a6a8c4b1144516824514e912664ea842113a1115e11a814d027e392a225c4570616051c461844b093222a412281688933051c7478169048e21d2225c457028e0c2c22584991151112e2258147118615661f98b3688af051c228842708ae15645168a7508a20fcc67a89d48ab30c2c24cce8f02d90f360a38451079a10c42108a76879b29b42128a668707051c228835b85f6231421288be86172aa458142fb884e10e453b41f7828e114475389da82d3051c2288f80828f115417d814702d20c2c0fb8b588617051c17d845506420c2c1ad863f07990c2e190816915620c261808b3e82d3051c17d8b01064205a45548b3e82d30bec0b483091efe2d32184c455061105a62ac814716020bec22a816906130bf41ad4169855e2c4c0a7845108aa126470f82e907162d9c3128b6d091216fc1c18b651ef23d845578b2302d215b477787450e420c241858a828707114c22883828c4b0e340da8f8316ca0ffc04f83d51e5236a21c1c3ff070515662ac814788a211547a88147062d156617d8aa907990bee2ac82fb08aa114418b8b008ab30c9c19086250c56195c2ac8aab168d195e317861d0ac618fe24c8b3e8c571894190862f0c3a157c22a849906ba2cfa312c62506420bf457e4625864218bc30e862b167d0bee317861d05f6189431f8321167e18ac24c463f85f613bc3128b588c570bfc2b2462585f613bc580870d06422bf217dc61d028e0f3417d862516c20c845a34625865a0c9c59e43cd96d60c9c5ac42fb88e211f46c382d2828f11c423b845108aa3dd46e783190c4a00341678f691bce0ba40a383cd06662a745538a9f1542123417d8b1300122a8a1e6c625083e2a945b582fb014202dc1e641478c4a107c09f8147078e04a43158b7d15822dd45528b5507aa043c225462b86663dec54f46258c4a2d1c1998a9a8c4b0cb41978aa48c2b0fdc698460d80aa03ac5bc45f7886a0a220d3c495034d022e043808b0a2517ce2df82f105821b5c36987390cb230aa2f7c06313b117961998c928bc710d44d945cf8c9207222d8c0651e4d167e323854e8b1f0dc41f3458b80fe089a089c5dd02250a8615085838d9619dc3674037806e208a19bc24502b20cda2b9c0f70251070602c84f903810256040815900ce16c418380950c1a38e4339454d8116006229ec15b1771135e1b88ebb087e3a5a204c0f302ae10220d3c1a702e508764b589b51372268c10e89bc89ab1b8c048446589ae119426a45398396362a298c24512921d4a008c01119b9) (ReplayFast.packedGroup 6 0x12fc11847898bbe1e222dbc0d7156a16dc0c747c19a8a0f546ae47bf91c2236c11d88d88f7b20bc41b444b889623ba3ddc2431446091c4da44a5848e08e449f42df894a065a118cc4905be234425d82308a83150404681ea8f73109476982270e2604c43858e4c87cb2fdc47f83e507ce12f45c047b78a06152a3d8c77304091356512842514410ca61ea84d4864b0c943d883288633040418c47b58376006212fc46f1c390886110825f02a11ece2a084b68f630cbc5e74119823e04640a847af99620bbc64b438987a20e241e74391840a3a941c8477381561dca3d6c8f71202244a33fc8dd12a213244a7467d8cfa19fc195833118451e7e6068ccf041a31b237cc3cf07a202642058f72815f02bc05586f904010e262078388854b2ff4642820d18c5042614882a504d604222f2c79f172e1794647479f8f3e0cb41978ba48f3f33241988ba0867b1e7c19e47ab98320f4200dc01b072f007c00e8b8686532eec1948d1c844b143454841e1872e08940f047a985e232c23d3c0a71a490dde1bb83ce88bf117c65842d997220b6462347a5886e22da3cfc79f1c4a2e923cfc3230f3d1e8e70b8cbc8f3f0cac5cb43e18f3e32446678c0d07c231b20b4c3af02d11e866f28e110d351e7e0ca8c3518722fc41f08c448bb7068c47f8302875332145fe83af18e50e6e1d4839b032a176a1cdcbf118720e6c61e43a998e62ff41cd8c7a87433cec1d08c8d075232fa1d0c3a30742323a22fcc3b192e319c22f8caa8f3b11ec7568c810b7e32120dcc51706a9006e5cb801b17fd061e0c381b88f37230426488c28f3329ac48b84c914d118560a981ac89331324433406d9dd201b40228c5483ef083c0fb4169841a05a2204c42708110f2e1cd83ca868304ec1a0400985de00221c6c15f07190bee21b82fa87c30ebc1f040c1875e030223fc01d093111f623e847e84bb190c30a41c384ba11cc0e584711cf6070a108c17704210f4e24383d28013122400447938c82384a337c1c70cdd1a9615786a48f233384683414d829a27e41208a3a86ff0dfc518405580a2015417c478f879e0f4422083888f1b330c6468c570d422e7a3c5cc69191a33141798c088e8b15dc3a2478989c210fc1df84148f0f28cc21c88a88f0b190c31e8a3e864b352c5ee83251a511e0e3c18785048a090c48d47859216091c518478391d6090c4db478195ce11cc0b9477f9736322c1988cb28efb113c226840f079d1dee1398db50199198e3318237140116663bd89a70b3226da3bdc77b140a3a1c518477b848a08ec4fb477983963bea3bbc92311f624323bac3231a011dce05781508ee322b412088a08edf10e4524476d8c7216442e444f796be288c1fb8a1c896311f427b84b1036913ee27284fa8ecb230c53d868514291d8646787608c3b293c1fa83f90c391036227840d079d1d867ce8431086623123adc435086e22ba3a6c0bd03691bce3798c488e8b15d405a4735956a095218cc05706311cbe01a818c84c309841c84243848609240cb42a38c8a0a8a394c50516b638b222ec45d050d1c9e0bb818b04232b1c10840dd8282016c06e4233852a037400c8151015e08ca391c1011f2d13365128a3713fa28f426689868e3b080c566408382f2020a386c4331dbd1b0652183f3148d036e06d86c08df714dc7a546f9852605421e6c8f507991bde43c8871047e21ca2aec6190ab90d460698019014603b2156c2ad06a11bd624e82ce8de712fc55a43cd879a065c12487228b7b292445884391366286a258c4b10b791bc65228989143639ac50846eb8916121c64946e998a2320c0e38b948dc70a2451446dd97260b6463746d582c62b4a362c14919b11b0e02a8b4a82c3058456944fb89f6120a360c37507cd0dde1bb844c8b9b19042e6435b809e0d5a18fc31f06b60f3a35fc3211aad199e6718bf2837b199c0de46b18c9a157a01bc11b006d1ab651289b50b22288a0dfc1bf0d5711c40ba403782ea045c01b46a7806a0622341c5fd0d051a6614b81e503ce00c4344468f8062063a294c00d0a5100de2378036868702041a146898422063a343c1310685128e2d7823b094514f60ad853d0c1e1daa295cd1116510dee295837a8d0718040da467f985230b233ecb89171a0c8c5c5441b8202106a33acdc51e45199e13181508cc727d411d8a228cbb0714742463180a2023a30fc61f0c62157a034c06900ce20a232bc063114d18fe01f816c83f3170424481f8826b12f409a4529801e14a2268c15f127112a6254848b09a118d607580e502a1028602880a087030e0403a462f81ee0542315c0a700311896069867c8c1b24ec49889330b3308fc0cb458180ae0542084c10902a114fe29f81968aff015c02982f885d70bac1014579842a1dba2b8c5df021115be6da85511ea914fe1fc86248a63257c4a883f31299116608180ff0031045607180e7070211640398115005514967578f3c8a0b0a5406a8150883b004c0828dab0839134e043836088b30e0428a807288ab035c0764453890207aa01ac03500620542228c0b30b023c92223c4891b09100e02a8150879b23d44728197047e239a050c0a10c190f1605089cc876f02846744011814200420dec0a103790e5e050853e87230284375438d814214921c0c0a11dd90d6e0508578863f02842b8419181420642184c0a11cc5))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc0b587bf043222420b5c4fd10fa091c321882702b6118438c873d0e261af4327826f0ec6220444884c90f2605ac2a78b1d111216142c98613111a222c78584e1110a223c75f8db310fd1d8e321815b08c2086638986bd0e2e1adc43e826f11023a3c36a8cfd10de08d443f8ee51b6616bc10c888d111e371c0bb81790bbe222c43d843f06e21d8c20c460f8c86209c0ad843508c21c5c38a87510e8e1df427e887d0b22383c30785d31d1e223c43782470ed61db410d888b0982223406b8ed91d751df62fc859110f914062808435113e209a3bcc6471a751dd600e88cd13dd0cbe5f2832f1bd234d2049cd7f01251d963fe86b48e9f2f5c365871b1d6d0cbe197832d17cd0f160da8223078902b670b8e19015a03b2394c00f008104d601a81348df70dc409146bf8c861afa378cba70662325235fc64712c519fe3098b688cfb0c9c690442d916a288c52e842d14bd18c63a78b728c3f3aa4441459b8a5e29ec2818a788af71de4143417d895605f22abc4eb1e8513ee28a80ec89bb26cc4db44d998f232c40ca8c3a879313ac1e444cb92423ce43f944bd8eea080201cc03900310b2e24e82ca8963015c18d448996ba1faa243c6f11295120e1278e2d178a15ec394447581a603b2220c967088234fc2468d3c8883121c2448d40879312342858db11b590dde19686be845b08b411784bd1d010db619e88ea863f0c7c33f8e51099504ae43d886f110a224c095887e86670ccc5e18bed065a2fa2199c3331a7a0cbc6b8433386660cc469c42d589120b5218fc8e11ca2237216ac5bf0b2d07d616a83f907e607d216ac31f05aa109c469431f94ba0fc454741f59166109c52b41ab835610dc407416b8e2e1c643a8873d0b361722039c0e900e61fe43b4856080e718fc03987f902d60c041e782731b6a193476c855f034a1bec061407386020f440fa812703ea05ac1e8831f0a6e2a04039431f8efa00fc77a87f90c3e0d6412a80d501d60eda0fac7f91db205ac1e8841f079e07141ac838b046a0ba41bb810b0882057c1388db5007e0bdc01e825501862ad407b831f0a0a0db43188f8d095a075c0c3809b081a121433e81f50792120c10684748907065c00185bf0fda19ec6c18bef1b110c7e3fc83590a8a120c1da831e89071fe476c84ad01850dde3fc816b079e0f4420f838b046a113460d837106ee0cf4206c28906fd0dde3fc81c50a8a0c7e00d8ca319862b6c646416b84f21fe4328827705220f441bb816b049e0c7a0b5c82f02d6395a1bbc3d1079e09dc226837118361fe4174824f04d637143c5833d0eca201c0cb431f8aae137426c83d1079e0c7c60d844d09060ddc1b884b086ef136426e8377089a103427d482f84ee1ad41bb84e49047322c4118cac8ceb2ad433a42eb970e2e9c1068b9283ff07fc175482d988a2fc41068c349053302c635820d19952096609856490470e946024821914a27cc3428a0a8d0f1a1c153481f8292004240cceb5103229ea3b2c76507e6284c45e868514e5207621c843710d1206e415843510590dde1bb844e90333ad421b88d6835f01fc0d7405580aa144a318c1dd0c6106e602981b8901f108c45544f5832a203a130c61704c110362ef840c896313d4258452585d21492130c62304c114ae11a852a902f220c44884cf104d17ce24483a30be5204616d869a901f1704223480d8a1a079a405c03d003120260ad884084830924120884a81f303e402d480787e6274a402c013016a0de418e403191fe1a6c018473f83661cfc0218b98900736345d14329865232aa400c11b022e00aa3ffc01901421fc20ffc29303fd1ff601782f7118d1fee24d8f8c8ff300fc73b47f79922303466782f318d91fd648f845b12191fce52884c914a51ea665687a9191512fe17b83628067379401984bf08de2e123f8c48103c5172e32185ca8fdf36941838c1501951fb663085bf18bd1fae6f28d690d351fa653583f314c91e1e03780188eb71d6c3c340339bca12fc271803303c51f9e6578e6117351f866e283ce897312040f3403196c6062425c803106ad1536043854c8187030c12a47db9a5a3d3a3e8c4110fa11f1e0078f2a8f7f13242a5477189923752101c065012502466cc8090815f02bc10145e1932a218c5018a6b14d20a3c48b45098f8e14222b8c18b042217840bb8ac7031606243538211001a003c2b84107820e15821a2c925068a065a11bc7710f7e091411b8a068eef3b0c51f47718f7e27e411d8a3a8def1dc437b414d829a1dda083c10706b91f6676c8bc48faf2f141e647718ee2092411e88a48bdf056c2f746579366195a3eac5d908111efe0cb89bb047e26a2331c6630f7d100e02884028f7f065c4d2823f136912963df84a5032e090449841bd9bae06f2034c06910ad0ef65ca832f18fd01a603483bc817b02f46de47d3801e023c3b947d18692054232bc657109d0d6e024835a8f9f303c5fc81c7170d1f36628801d0f9713ac72347c79b620b1206ec14901b91f163e287c7065e0cc468747c7976a0cb45d8477588e605d2190c3210f8e0cb43ba432199f6343c1908d028e1b21dc486870d05111f2648588751232109c14447c799f20c9c67847c599f633e41998baa856b0ad467b41878a6e061a3ddc7bb121223a412289128f231e4467944cb8996258a3e1c32119511cbe108872e8463) (ReplayFast.packedGroup 6 0x2bdc232848b158e07e427a8af30e62081c75886d907960b1a24ccb0b08c911fe0d28f0088f300ec00c44658ed22c42196c48b1d350c8e1d781f685bb082c76e42ad87e63daa14bc35d00e60d7a146c5bf18d107c630a8a3483370c4453f41558c8a0554363869f03361324435845b14f905560aa8f1683b716fc620417b94d2218c51489170f3212d45fa819a8113219424c883280ef149c0ed40098a520102002cc0909422ffc1788471090a11bc1d1849b181e00143a486d9061e0b04537801b065a300c6058c051b8611e460380091801001624d8c0f181216fc2508bff07460bc4002817b038602240e88e5717f217ac2f881931816049c142807704ae300c53786d10da6365c32c8dd10a0611920bdc4a117fe126c6078c0907462e1c3ae86db0ce20cc400d800503da070c0448bf90f9e17c4350847f051a3bfa002c4a117fe30241d184850936303c2df858505e20aac2378bfb0ada3b7416a820b054a05c45c3801b0eba1b443698d970cb20f4c5f8819d02f607140e58bf909d61a8400281f10ca905ee0ce816c82e30744592408983862fe42508bff18120e8c242849b181e16fc23885970ad6301c6da82570d422e1c72b81930be60cb41918c0b1b86300a023cbf117f2078c04281490276022416e8485008e127c6084047808e15b42b58bfb0166301a023cbff09da011c257809b052e075c35282ad038a0e041cb408983ca078c04484e30292050c3a2817b18022fc4608856917f202140eb8bff092205c416eccdf180505ee29d862900660b743d9417189da0abc0b384af0d2a1a9433281c502f6064c0b8432b80a6153418d43278656329c19383231a721acc6b04565813a15b471a432b8656329c1918c9086571acc246832a8a1309f46c5448d83a22c82195c32b17bd04d631681348907058c24141ff8c5207fa23cc2f70919098604386a8831f189c1304189831e11e4237880d0311042613b810886f7123c28442d788f20dea048c09105ad158e2b283730ac5177e4a9885c8ae71934083431d8a6a0d7216fc31d0ed2158416f82fd0d6a14d46c942df9d1e05b40b18cfd1d1e1da418e86511c7e1ad429a85730daa03a42ef827904d609dc2d08f8d08e6080416f8cbd09ae358c7ab42df8b421d842278cbf10520b7a2efc291053a3e3403984730e520e24184458987e623f4493812f1209160676c8e648ae70c743b48ed91cca0c743b487650ac115760548f2289771eb4474431d9d1e39da0dcc31d03720c5a1f4c3730ac90b8e1f483e709760b8a291c15f0ae5140604b86790b3d13a6321864b1445135e1c587a2894708640b9448d868e2baa217c245126d0cae1958d4c882b10d43d2437b8b6a0dea1e5cb6f15590eae0a1813b025108be0a4822f0d1d051619687c2822b0454090c05d1e26074477081450522048422e42cb878e0b2a1cfcc4318662e3c23f8c38869f057c01e80e5023215ca181c30307560e9465f430398120e7c605422998ca2ffc1068c9484470d3c181416b82d6321a0d9c77303661ed43d841b38ee608a42c08018804332f41e78a52800b001401081b303ae06320ffc619044607fa19fc64307f20cfa1c9c14907010dce0e98a1886e3217c1f9885a866f03a4744433580de189216cc68d0d8604a207ac935108e25bc4f189e501ea26c215ec24f02c602ba10cc47308de1f1c79241eb85ee39ca0b5cc0107963262095c7b11ac60812038c07102d6222a038c87d03d6224c038812b11060af444882d90992131c10c886e85b3091464041eb912604ac44182bd1122192441381590f2e1e54260887d048a0cdc79882d90c26148429186c70d961b243a8871b0e7a1db42e4854b112a16142c4848d09fa36e4270833480e3224c413812b1106056415e8891046a3cc4365871b0c9201c40f5845b111a221444480d705b6163c44383358726223a16cc6190256220c15e88910c92209c03881eb08b622344428df311110af6413812b110605643258e79104e37b404b807b1112224c0f58071110a2b444464219807e2212038c3f300e107be2ae8e0a83d70fe4038416b80e20fdc449407180e222440f5816b19fa220a0f5c87f03d621bc43e8239166e220c095c8930256221a0f5c07111223a3c30f416b966e05ac449407191261514038888302d6205a038c1eb066a01c20f5c0710bd6224c413815b189a1c7c36687190e7a1e5c3ca886f11e61efc26488830e82171c09585210a4612346dc858910f901c6449882702b6313438f86cd112a07bc43f887d0b2201c444181eb049a21bc26485c683d7209c0ad8c4d0e3214740f541ef912a224c413815b094621f20bcc179187d07ae6bd887a82d7091443e412b83d62244095860f112904ae0f588910ca2209c0b1876302d6107c21784231116223c2ef81ef025614dc34c821904de3844381841507e60dc444641ef82d6108c447842f111607ac448882702b6190c750888d07e60864231412b90f621f4413815b10de190c43f8571025605e40f7888d07e627c415e41ef90fe21f403c837306e2389c2f384e9110208040f782d883d7209c0ad876310de1324280889502d621f420f842f0846091c445888f163a177c44683711d42135c2f38419082a0f9443f86290286384437381eb10f51d8e74789e71122193c280889482d7193c4f38643104e056c23087190e7a)) (q (ReplayFast.packedGroup 6 0x226212cc4c7107a190c76787190e7a1c4c35e815b0f6e1d042e380ad13421844137827b12de25f444c820b04b10aee4c182b185262cda00ac83d002a24b2149c24512dd063e2608016806b00d40c7426993ca139c544425981e20962090c1210c69090e09082b0847304841a741b3824206ca119c1210afd0886090880083ff048420141f182420e4a0efc121078901560908054839f04843f741b582421cba08cc1210231066e0908350832304843414037824200da0c7c1210d1105fe09086a682f704842684035824200d2050c121014105e6090819082df0484184416b824218ca0aac121060d05460908938829b048417c412b82420aea015c1210055028e09080a2821304840da40dd82420542009c1210722004c3e940bf82923c32056c4db098e19fa047c49b0a3501ce090815f0c5d011e48e88f9120604bc475401181aa0042013c2610031008609085110c9a1d342af4017804201cc00b8c2103c900160028c0c802f064c0398021011e00f418e809b05d205b40e28f8d08e63df460e82951cee03a461881d7002e093c13582011cae30843fb801b000a042405f8df70cf6324c5cb8bef18a5005e01085370c52064c039808f007a0c7400982e91efa307414a8e7701d230c407582351bde095406182130dbe08cc0fd8db50f4e12dc0ef819b1cae005c0aa8a3903e2214a00bc01b0136075c1cf816b004e12bc023817f002e02ea047c72918421fc2039c0211bde01cc29b835f09b101ce0c9816d0042072c0f24021832637fc0c9816d011e00840c981d10396074c0568f8500e632743ce80dd1c5a05341e68277025505362208c81186e32146398b9518c6320c7b68c5102ca12ac155801d058a15b427586928257065c0c983cd047209e4135882081bb04840c9817308e6039c0e981cb03a21e045ad80a704ae09ac13882f90562032c029838b067a1e0c7104073832602b47c281d3039607440478073004204ac0b98473193a1e746188675029a00f406e886d133e2a2403f816f040a034407681631476191c12181c882df09ac1398a3b151a090c0e740dd9f0a19d41e883cf0f4e1dec6e28f5500321e3c1af8c1b01ba2a44130414d9862115c3948a53148e1be419e40ad80421362039c193053a064c0398c4b1db200845e2811505be30c43ce814d091a0f42047c193053901ce0c9802100e6023c056412b83260f846428c7317fa318c17982e91cb23272056ce2d05be151473b816d079a07146398b9519063db40e587cc811f064c0108e2d05be0e2c04780e7053a198424b849b1db215847c28e65015a0f3415a408f8256023c2ba839a82570f841d4408f8716064c618849f02de3e6416985110b3901ce0108193053a023c6188072811f39dc0b98ed908e62f142d34073832605cc0c9829d00421e7416f849b1db22f143f0814c804304840c9823501d203ac0728c1d1f1a3df473b816d186211c42398021007a023c16f84df1db2158403983eb06b2095406183850256147c134827308b2088400c832b076e09c420e833d02461b8a047c1210326008401e82e902da07147c6848501d23df460e8c311cee05e40bd87f7000a395c610808f003618d41a78459050617ac084818f013a31946378c710dba0f24627410985d607fc64a8cd1066204220ffc2bd041a1b720c7cdf7192a1594632408f80f603a460e8f8d05d23df43fb8005007a05b40e28471090a30c473b80e501d608d472b8c21031e023c0ff82c10bc907fe08482bd136e275c2e78844831f0ba40298087067a042415e89b713ae273c188884482f704840bc80211f1a11cc0c9816d16b618d40bd8013010e063c0ff82050a8606d4139865282f704847c6847316b618d403d8e57007a11c40748f7d183a30c473b80e501d6006404787a702f6107c14982c182420cf43e8877e852729a4113886282f71e9c0748c31046a17940bd417983263e34239816d049e05e4135820082f3048401082e91f1a11c40c98e771efa307407280eb01d21fdc72b81790bca0cf4149877e82f3064c0748c1d1f1a0014127816d038a12147be8c311cee395c6108109057a065c26485bf12e205e44d542bd905a08340b284ab18ca313c63782ab058213ac2c683c8821332546228cd118e22e9c62d82ab05820594255809d09d61a843688f711bed00160028c10804304847c68473032603a47be8c1d186205b473b80e501d608d422b8e590e5201041848c9d0052008419182bd0fee132c1e883cf081e0422191c121032603ac18487291cb23e342398f7d183a08d4191873507110c8e52888591316287403f85ce8043327461882df1db239941c488591c2e262c50e807f082e008218ec1210ffd0abe090838082d30cc40b44295890a3e32149c4110fa23e6c31a419d833a128a148c5bf182106f609081bc833721b4544819b147505360a68923140e3e7c4cf42078076116209fccb118f232d41868c048073199c01c413d8a6e2cb2096c31d06c5011615780450cb50486090847f15ed04862328293052a04b45798eeb025a2bcc7588aad040e2c1456381950956048458c85c1041e15ac1ce813f05d23e52096c12d027a1bb4090412d963217040964121958e2bec232847f15ee0a447898a9515e6048455683231f0e2c62148c47f15ee0a5414884990cc612641e58c1f16310f2e57d801d08fe) (q (ReplayFast.packedGroup 6 0x5fc04286c50a260d9a0bfc5370a52068c00880090c9a19446dd828280130dcc0d485371b820c04004417982b6140201ac83710aa08f44264031806a23fc01887a0806b05e40068570806300c413780351bca05e60c5817f04ce1c9a01ac4f90d86099401a41378ada08347a041278c961e12056c1a90ac1023604681df05be02b2046c08d117a0fcc46140ad811a22f446183f31186049c43a879b118202b404688bd0b5a17343aa871b031a20aa093c191115202b4461808d0ab222f2056c1371152230c0c88875048e2272046c0ad115204dc461808d11620fe40568b37115102b6415808d118605e409388a3011a22c4461815b015a33f44604127824e074c04688b103b2230a093c08d118616bc45888c10306131c454823f16890236046812683bf3aa445441dd8c96116a0e9c2df115106464618e8f007e060a0c6c3f31f1d05e60bc88b0830722c40bc88b1118220ac0ad80ac82f3058c11a882b0c860fe476787190e7a2b4c46084c71baa225c44e8247047621d412688a2826f04dc4614127824e22a209ec5a90a96172427e82f8811b230c0b1803f10ea20ac01e815b05be23043cd81ad11720b6c75f85b711461b9c44b808d0d3615040a881011ad1049e01f8875024e09244614127905600f401f8127117237cc16d88c30c5216dc4158159024e22e4325829f0d9619dc06b8b3707321b3c1fb807b112e22ec1ab85410b1e35a209bc2451139049e04084171185046e6498d951911046609b82a882130f1c19540f58fd20fdc1f78a7081b3058c06a843a819b169400680ca81831c4c38c86bd0a3a096c0988096817f1da40b9825f002d02ae0c4801681232eac1788bb2810f1b041f883f914e100de40e881a80270fb41a680be801f180c0078577093e168c5f582731bf21dea007c577018208040098037001e36d45588df9067608ac109849d002e021c35982e905ea30ec0488c96801f17fc2bb80c1040217ec00980370b72077c6da8bf71562033410280ab001e18141ee8df9001a0b9c076816306be37fc01f8cad0a7e1ebc274837101b207d43e040d994b2287c525824508b5004e24e8577018208140668517059e14342ff8013040202ac075803f044903362bb849d0bfe139416782ff0abd03061398d8a817b08440c640878aee168c16780cc806f17fc2fd8108801b09f45f5800c805300b4039400d84fa00340928037005200fc0e94029805207741b182d6806f003413a81190052111422180f5156e30c2014c1d30c9a06a4742803f020d003600681dd04f617ac08580290a1209d425e83ad006e0f4411b403798e632145fe80c118c500a6006812703ba074c715827502ea11cc744820501b20942006c11903ba074c0068e851c5609d4014850902ea11cc5738e8902ea11bc24a811b022e05e401f8361006e32c463c8cb518ce30ec79e81f88053088408b814d010e1452006c1d3017a09d408c827b01920314014866b001a155429a850f05a210146cf83250a4a00fc24340bd86e602f2014c64d03a6158c0ee803f01c60d740148258823309f408c81dd03a604f4335819103ca079c0c1881e8323046413a815f03221aac16c413d827a064608b80c50902053209ec119024f074c0ea8128823f37941da411983a6049c01f813d0322047c2fe860104fa110c1ae8de51bde1fac24483e30231049e3038127024a09d413e84450886107c0ee827b0e860ed455b8be109ba0b5e65a8c05041e31e2094c8c902be04a40a1825883bb06940e9411984ea07fc0ee84f1023218220e9c27d02d906fe06a8072811f06fc0cf8dee801b155430d800d09de074c047400d89de143c303860307d214d4299855309ca0c5c77b84b11a9e1f6c38882d71b46003441282d10fce14941688e8d074229020abc1570cae26cc512884f1d6e17bc38a81311d150d0620a876f082a22c2170c2e305c10cae6fc857717d609cc2d2432385e2122c163431d89220c3c70086d308ce1cb2184c01d060f123c79042d386ee19f469a42c186020d8a15fc03d0a2a1892158c38b156d0a4e07180728053057c0a48029010e13ea12cc03b00e504ae1a6802f00e5009e06b8072802b009c00a8982804f20f40ac8027133e37843658677132a17dc1448b37134210dc21183f31132266c4cc80fd02f601ec13e82bf1259009e4cf80150526260a00ac2df133e009c4c18293132a26740138983107a12d43658677002a009c4c1825902560a244ca843504fa268212cc99d058222640e9899f0562238c264825905a6268212cc83d133a009c4c184b50d961c6c12c841f1bc5096641e899d004e260c7ac8997096a1b2439e86c70ea205644cf864104b2167c58e8613133217246f982f98b0a38aa169c0271306267441e869d13290b06013898302570a4c4cf4027933a09644cf883d02b60ac447184c9058208d458e89990256265c6f98629004d04ae0ad81ac804f00f416d8f230b6a058c4ce812b004e0e1a095c365107a056c095837d00f6266c11384270f72226413d89a08583267c4ce82b111c6132441e815b02c609644b78247163a266406b80ed007a06b44cb8df305b618a479182bb057b08cc29642b1807e09664c5899f04b20b7c4c183f9056109664cf898b07f2096215dc0d707ce0d041ab4259933a0aec4cf898b04b224b413c826b04ee25bc4d0897d0d0a) (ReplayFast.packedGroup 6 0x5845d38c95066209ac02340f382c2162422540c5811e00fc0b980ef01b211cc0538e4e811f28645928cd10f3a081413d826f000201e40b68d8b06be2e9c64a808f0662124c4ab4095812a0582038c93701e620ec062895d12c61afc1f9807104a6093c46f893d024a053c35c4125818a25741f9883b024a1d540a7c71b0e05049611a876702ee063c2594071818a25744b183f30d7e03cc038883b02b6049476787170e321a7c35b87510a3a053c49e809700f601fc241892f02ee060446f831f048e06620a7c23b17fa33fc7554125807e03642528c7c81e720ec062895d128e3b14365871b12c60fcc38140718d7e00a40388125029e03cc4b2414f842220ea079c83b005201c413780f2824b00a40388e9f029d03ce4a080f1054e2552062c0f312b203140928070829f251c1108288824b258c49b80b9029e10cc12e83f70b261c5c38281250761053e2d485bb127a258c12e83f70e2e1d4449b823b0b26172a062c00d018903ce062800d018a20ec038814f087e25844aa86bf01e5053e038814f107601e40c88ba0829f0314006821e818b25940a7841f087210c4212807112b203144b0414f92ca053c03882131075053e0a782350512251c1278963126e24f4097821c844310bc4b1421f9d3e01c210ec26d1281084e4b282118c7a1a1c4aa41918322018c4aa42058a5e08120dfc249099210f414f86130ead060e5c38ba7075e2e5a055c1930155053e014815f08a90536014814e824b0d94705411786be3afc1b140fd802e03263ce8160818b03f40c14029824a031408b8e310052005c06440c5837e045c3c080e9005238b40a682771cee04546ff83cd0f8900a608b817308de031437e84f30051032614e8dff01920e8448b41bf84e205360b6811781d206fc74780c502be045c121803f029a134c00041e18a9a0d720dfc1e1007e03240d4800d00760a4c071838d018a15340df8231059a32720f0c03f019206a4006803b0526038c1c680c50a9a06fc1188ab50c3a16844e38cc4837f01ec07185a1016e06fc171836503c2271c3318c8483c3078463e84f707ea049c1fc81c910d9078641f823703120fd409382b91d9e1c5c38287770b6610c41d841bf8b42187473f8c7d0cc620fc11b81890572049c0ad821d099a16542188d471ada0bb41d940959a2214ac63e40758a6e114a024c079012a2864006817503aa11cc26f86b51e363c445778075009206fc38e411d99222ffc64a8c3903ee319204acd8b0a6a188c30d8a1900f23ae45908e75023a04547c38b21075a2c946ee879d07a2256c5438a7f147621b404a8a6a836b056c19f4135826a06d2003c20b000d06ce3208770806b0bd401a40cd877e0332057c1b3015d06d60f081b483e304ec0f840d581aa08b2102c59b12ad044e2f78eb70262044c38a4161840a24ac31e816110f220dc343891a840b0844102827311c108160b08879040a10dc48d4205840a24a40b088791cd220da108c9071236081441b816110f203c43bc82a681e703cc15342059236058443c843713660b7c4874161843e081448d843502c224a410988e11b9a20da0b0c21102c1087e487800d1256178c48d4213801a24ac48d82770bc6243a108c8371236056c006892b042209dc13688e11cfa241a108c83702b60034495863d123610d4230871f0d9a08d43a9890e840b003449541f586ba00020f2c35f0001078e1b1800083b30b7c1b141b99daa283a0cac803173d062e24581d8831306244b48979032d06264ba896b047626120bec24513a1037e0c481e28073312401c80de827f062c39041098cba1ba204fc2111f29001e3578697042a0654235800702f9003e04586c4800304fc6ff8001156e04fa000c13f03ea0ba417a819f195a042465a813f077632ac64b83d50002301404f83c1195e0e2c0f2849d1876117c1c185770dc21c041b583fd07fe32840dc800f19c907d60848cb50dea04fa0f2cab1027f1da40008c051916007c4118109196a32b4658848b093e3e3463c81d9043e30ea084c585021200043b48f7d027d04260008c05195a0e9c645801f0ed232c43d485bf064604dc3698c670cb207940ce8c3b002e111a000ccad0ed232c40748c7903ea0a740c9819f187604246458ad70e561a5c102800102fa084c10a8d7918cd081665680e918f207d414e819f18761da4658810919162b5c39886d90f523d4c6598307022a2e6a084c1f5053a067c61d819301d231e4656810905960f1c55d8c6705d2033464b8215065107d60748c790ed232c465a82050416319c0fa84a1059e03a463c82050ed232c465a820b18ce07d4108c03f1bfd0816656876919623b8c65a40cd815215d40664201894e1a2a0facc790b0a322c24581e5180a029c56481f505d204545cd801d058e1b4c32c84f51876067c01684ad02da05cc3c0862b090211cc5ad81b70466016a0facc8b03ca301463c848b06d204546568c3b173600740ec41e5861a31e20efc5c10639076617883c31d320c8a0e9c2330a25068e01e845883230194033807080d301a45ca418d9a0a31f20c5c5ab0ba2161c31c872515c9060e06b89ea82ff0d3417040bd817a005a042c3271ae100d6167846f05c900463de824100690026004855b18f2002432686510c3206a429b85290fae068c0428011050d021629b8529001218640d18e890022)))) (q (q (ReplayFast.packedGroup 6 0x3dc0af8f530d8a3db40ab402b80520cd4004803f000e00ec63e80790a6100260af800901f600ac020805500923d4c02c82fd057e3db47a9804f056d016602a80491ea602cc08982be8013002422b80290c490026004815f005203b471d86fc801301540248f53057e002405981128013015463e805100120c04006801701e50126024805580d201460af80291c890126014804900a200f463e8523083e002416f840c80a3057c01481190d8a055a024c16d00520cd2004c029007a06fa003c0590012022c74780130326001c024836900a207147a98beb1982333410b8c41199e1e7406d8c6d041615b410a824b13f61aec4d983f50e960e52003c36900a23e4407e80091d1e004c01d80911f2201241b48051038a012c06d80070052038c073853900aa02a464e40078d8a35f40e0800681b7070c0ba40079ea63e542208c3100360cf408e82c905e21b446628c69000e30fa048cf9100920da40288009038a3d4c06d85c103223a3c76c8bc5012200a40e6827f040e117206dcf9100923d4c249409189260c343e7408b80b20024034c2df079901661b480511ea61f62024c1c5009100be1e883ad046d00260e280091ea600bc01d81f51d722c840708c7d00f21acc1908086805f07142108008804f3d7c0d9400981e207147a9802f02c631f4004802700a20164359856080b331f4048818d02123bc45d6808d00c60fe44334051838a2862004c02f027607d429a80f1038a0d5c1aa86b30212070400481c51ebe01a2017c1f50a6a00bc02c810900a211d202cc02f03ea14d40718c7d027a022c06d402f838a01640178c7c80b307147a9810908aa00d4172847702f205040a480d302ae01645d6417996ba06f20abc151010e31f2078c109013e00a45fe81c51ea60b7c5ca8c8318e600345f58f63190a05a463140db81ba05fc1ab40279cb200bc084802700d21b1408c8f530c4a05ec02c8087006a2eb2013c109005e1b14013862500b2357c0fa4027804e04240d480db00963d4c359815703b207045d6808681b7042406d8e6508f218a402881f4804f00ec0d4802f0d8a3d4c30e80270b0233ac0d48f530d62055a017cf530052038c0738b5101e200bc72c81a9021207fc02a852d015207bc30e40f196a203c40b6413d81ce03c40b7872901c6187473283e70c5216d41c38413057607d2078c0e701c600ec08481ff00aa11e42ae861c801f07d429a8f53015a00ec0788115027a0d5c3af800f059903c60fa85350d8a0d5c0bc8f5303523b647328f9501e105e6094835b0c4903c67a981f50a6a1ac435a8ee702f20ccc197801305de0bc40788d1681c314d47a980ad197102ce558804b9ea6158201cc85f1086218442c815d07ee10c470440138cc608d47a987bb0026012c0d48ea31c7d004e01c807f09d2004c0598a23143e0fcc1eb40b3807213a41504085835238fa025c97f132209144b6403983e2213a009c2350cc61eec00980b300ba3d4c3dd81a909be000433180e10b7608d455a8bf70de600e41a5834700961ac46ed85e9033216f42168cbf0b8a0212059c001002603842dd81a91ea62ad45fb86f306960d1c35885e9033215f42de40139892061407085bb17e609640008013016607820f8c85f048a210a0eccf5303521bfa0d9cb9518e600740d941bf8d8a009a03cc07903e2009a0d9cc75190212a4639419b862e11c40b941998df61d820bfc1c50212098c708417d854a083c1058bfa82f30ef4639413d81ce03a411983490335044e3c8804f175d03d6293807f02f103c640c808707f21052038c0f501e209e403840f181ea03c4465886b102620545458113029e25641358a1681eb03c446580f502fd01c607888cb00e200c403c817c81eb10dc01840f181e204f451c40f18062178c07a8a8a80e3107c03880f104de285a038c86b00e2018c0a98e5282fb16c4435413d827a09dc4ac40f5806203d421b817d142e09bc0bfc9b3147105f643580f1054e190c544414f82260ce209ec1c5001a18c428c800d04d2168466840f5801a232a032c065006101de30586110a9d01ae255832c806301ac520803f006101ae03582e903c501ae0188e8f145229ac0be8b388063245c535803100d62904431864302b60fe4231871f0d9a01da035c001060201aa03bc2df11e628a2035ca6b00620004321835914c2218c48b8017005a0bdc1ec85b701e900c60008a6b14d219043cc891710c60d8c1af815b006228a40a784cf051212d40df80f5083e1b1c3648df30ea21cf43df813d080100c6000835f00ee058c0358ddd14da093c13c85e1006237ba03bc17f00ee01ac3278a6c82ff1944514814f14d62ce4520861900022cdc72180f480ef1864514814f14d619144318159053e1b2c38d8a690f323d645308703167203d46f98a4080d7218c48b8a6914d605fc00a828f036601fc501873b1bbe01dc0bb8163049e01aa0bfc00106c61e64000886314d20d7c6f7817f01ea045c7138e1c82ff29ac2f58d750b8d0146028805906ad055e1a0894302ae0a2445340a99b4a055406580a902fd064600b8160825300a4094411b82360aca0c7c44f03a6306a0c0c2c10001051601480ca8237051408d41138872044a0a7c917049229aa092c02906cd031606a8e3c808f011c0ec8000811f327425d4047811e07440478cd1018a00fc6ff80bf04f2) (q (ReplayFast.packedGroup 6 0x15c04d806f00e604840b580ff145a06ac50788391b02089c2c585d91cd2018402f807d1d3a030202bc057007e28bc40580a100ba04842a681e480bb02344288105020628b40d58a0f044e162c2ec80811302101c51385410d360d941a983e503d5015e5178851060a0174039880b00ae01d6029812080e7023407280eb145e191c037812102d603fc51687d5141d01be046885100f6050c1138067883e10cc3ad81ab1d2600c202ec0e5007a0156039807b044e107c0b88078801f000400386c5007e242c517885102b60d7c17b800f0272057c02a869b06ae2604548875913ed0156046864710a20c1418a8a2d035610246c085d30bb2018c5198a0f04e62512007c0070d8a046401f850502a20dfc7ae8c7c800f21440ad80e7000e28bc323805d03c600fc405805504660f646268a271be2260434d84bf06a5001e07180e710a2056c0338a2b000e00f4027803f0002289c48583eb05ee37b42dd83e70aba16dc33989f70a5a377c04181ff00ea2602003c0e91436001c4a28a310002003c1fc8f8518fa2ad47ae406781d221440338a1b000e0fc44a28a3118fa003c7ae8729030e06d403f898080cf00a4046885102b6013c5138ded0a3a1c6403380c700620fbc6ad406780520234428815b009e289c6f6851d0e323adc519864d101608cc0a2885102b63d4c3c48a3103560ab202ac0e71216214451781e300ba01541bf405d8052023405180c700f600c4219822680ab28bc4058233146221440ad84c9035a03d45138811130100ce02e80331382191c4208687136d00ce02a889b006627144db8eb70e32147410188408067193403387690065019e0338643032d019e02a889b1082013c4db83431371017644d805580aa26d4033805d00de05c415f405d80ce023c02e8eb9012205c40044091908227040068d8105021544234408f801a019c20f805d101221044e280931395019e02a89b5101201e420f8067138a18f44e587130e2a1c2c3a38091011e26ec23689bf136e3bf456c8507138224cc0278271137210ac4d74091883e17e42fa85d5135e09c44db85071265023e03c80670b662712033c029108209f449984450c0a26dc4dd80670562060a03cc029029a0eac03c408b80a205ca043cf530dfd02167a984de80f303a411c4069832602fa02cc30100010156174801280a300fc009404f86b21da40254049981a0a44604401380920da40098b25034a30747c687691efa03ac72c872908e6005c0b7804f04aa09ac13c808e809f2ad426b8389193a2442026cc7318a23db43e58c82806b1e7401a8c7d17fa31cc6408c63190a0bc409b403598620474026801f1812304460682f10069013600b804d181a31046608ccf0af231b2026c04d03160bc40ef8c44809b302461f8c6903ee3312009c3690ed2005c0f1804b00561acc009402b853a0322009c01300563272024c1e301d201245f5800f0539012607483690ed2005c3ce8161013e01243d48c9d00560d8a00cc75d0da20cc400e848b0556059c0e387cb0792130c00c40498026078a020c2ab0d260c2201ccf5309be02f2019cf53020d004e0208299009207640278f530092021430c81d900820a64009803914be2cdc144830b07ee107c7328e0b14aa04a40198375009900e60208299002600e42fb8a4680733d4c02480850c2e18dc0208299002600e40ac829f0d8e1adc028807b026635f40f481771a2617dc4ff405180823d4c02480850c6e0a6400981c88073210c2f58591028e00e442485df10b5012602880410532004c02a8049166e0a241b8841f02be035c15781288093014402082990026012436586770512107c214812880ab0144020829900260124365871b03523d4c138827d09be057459b80550b060dc401c886112a63b4c42e405582ba26444b6898d132625ec1fb8ed3025e00544c78ea112ed0146020829903523d4c083864d009f16f420a89b280930a8c14d815910bd01060208e8f009e1ab40d48f531db201242d084f719890126009884f02b61ab4511821b143e26d45128051144601242e989731441014620f8bd509a9013e0208e8f0d5a26d45128a23109e1f7c3ee801303523d4c2a28a0d0baa14f40ad8a1d09be053c10d88a7143e254c26a80499c92272a020cf53035215ca01dcf531db100662a38018806b2fc460681f917f500be7c381d1022a362c59083ad03aa3ae408d83d100610086607830d19a1006627f813e801f3d4c0d48ed9015a00ac7478009025a008400c800f013e32742de40199ea606a476c80ad025a00840fa84df005600ec004844f089a040413080d30032144c57f8313100a37f47ca87aa80573a3c7a98ceb03ea00ac020802f1ce60b9401a846f015a37bc1a38049010e381419e4049806a01242cc8c7c809307d41a38f53022231f4169805d107e06bc0c4404183523d4c358402f83ea3d4c0178347015900be01d8009005e113c226810112e618846ed402f9f2a00ec7478009005e02340d480411ea6137c63f841b05f501060d48f530026137c20d8123191e32fc1788cc6805f00ac7478f5306421d7c08a8e03005d00ae0cf83da8013002401f8e8f005601040288001000e18340fa803b02560d341a380d101a61e1c0e580f8808300ac0048e8f007e06a47a98013015a1acc64e402b801206a40258009007600a4015803f0d66) (ReplayFast.packedGroup 6 0x7c0058c910d423162001c001013e0744001847d16b6027c3b487a7007e1b1440580fd00b612b43d58024800700043b4809f0f4e074401f803d0a26074c0458781037611bc27980fc8003000c0008769002200fc07e40118ed2067c016801b018e00ac24084b9002202aa001c0010032067c016801b0d8a000a00cc2e90032027c3b480348037067c062401982fa0072008c629066d000e0f380df0c523a22000c38b03a2071404f8f5305d208d47c681a701d20a54238801100020024002801f0fee000c005828b04ae0a0c01185bf191a006462b400b80121e342df8c5b0d423252000c0eb01ca027c07483d11f1a11cc23881a5034e074413c86010bfa09541e78f53001602c41c480210001002e06e8135004e005c005836c802303ac072803d013e03a41e88f8d08e206940d38295046a0e2c0e881c51ea60ba40178009000a007c00d8003002200c4300843f0066037409a8027002e0cf43e4403387a2107c391833d00ad00c614181a30af500460d38f8d01d206940178005013e0a5431080c3032e08a400882c68007006c1c58f5305d2042c11c8027067a01b433686711b4e1b6c00182c5045100be0d280ef00d20582013c053013100562648014804b35a408f4007800e01c2011c007008d00860038116803f027c5cf8ba7074e06545d180b7172e006c155832305e21b4436b86d3026e1ce432c8b93003e2e742288ba3002e111c5c7401f973e15ac2df8eef15be0b545c98b951ea600241e9819d171d007600e8f530011007601181ed003a027c64a8769199e122c608802f18b613ac27e8c95003e2e9c24986f10042010c570837b0eea17540878ed50cd23832011c01d18b6059c04f8c950ed2333c2458c11003e31c41048c850ff600242758023038a07445d386f10042010c570837b03e61dd431d85470082043c1004023803a316c6088c71041232143fd800909d6027c64a8769199e122c00f8023174e124c378802100862b8412b87750bd6042c1424023982208240b88c848043325400f8ba70de21a8405c866e803b304400e8c7104123084642401d8396036a008c6d11b2e0072005c01100921e743cf80211efa05c41148c71013a3d4c00482eb0de20694003801f198a30c419186db0d022c5c011800b0111008e00f80ba8017007c155816502a6043402f800b00460154012869080430834146401d833a12b461081d71596316c0b48c4e802b001c00e847b0f3a30c40388641002a20d47c6846f1c3a308406c8de50fe900760d0879c802b001c11a8c31002a01c4256801702c220d4320807f0392243400e85ed0689007600387fb008d004661f81db1889003e1a48d628013003c00980e9022a0ba46418ba5013e324c00e8009002200b40cf80e7053a176c6618cd1004212442e1830f0dae1ce416e8c6f014e05b43c081fd095a120405740119986001c621809f001e04545d28c93003a03a4641802103160042010c09f1926003c1c783a3197603346684009801e04545d2809f192600740748c8300260ba41808cc3199a17140108c43002e01ac0c5833d00121792010c09f00260c0466686eb001e03a46418cc30b8a0bdc64f8115174a324c00e82e9005a067c2db829d19a20e8c18786d70e721c2416e83fb18de32ec09283b9057a15ba007ccc3000e06040108013007e0ba404f8c93181e003c00f83a5199a0c8c369865919a202542df82f31f1a111c63782191885008600982e9013e324c60780210ed2005c60e819d19a20bcc6374021800e06046418ccd001e0082008c181199900261d1838f19a2052c65d4007802601640098007009e03a4008804b05fa307414b8031008a3d4c19e4007800200440228f5300260bf419e805100260004180803d05be013c17b82fd001201142a280070066193404380390f06009a019c08d089200cc48e824914f500ce04682890e9e00dc0ee8a62802301740088f8d08e20c6c2588074802301440cd8033013e0144009829d00120b7c01e83190ed20214025803b05ee3994008864d010e00e40154011807a063c00884191d120af41e883848067027c0288013053a00cc16f803d06321da40098051007a00242b38f53010a0134205818f056a193404384e100721c32026c013007a01840228f530a8a106415e839706060132008cf5d00221bdc093868680c30714028816c80bb013c00940578512001a018cc310061015603e8096808b05c4004836e8067027c639400f983e004a003ca310c8601440098007009e289c428800102b6003c17b8ded07b214741bf871901ae2ad4230858f04aa00240d5400f9462190c0098007009e289c428883107b1001e009803f12160ba451786470302001c428815b0fc61f9402a8119001e202c15f80d30136023402b84611b02089c2c587170e261c54030805f00c604c4099807d0102260438386bd0bba251432f800b0d461cdc36d86e50dde01140338a2d00ba00cc519844f182e0e2c05a82c303da000476a82fd141e06c40db81fb1ede3172019c08d087e00c46fa803280cf056c32384610e321cf4389870b081239c430885d700ee033c262850a808b011476d8521019d017602e80b51b42179c0f681b9146501761b2837906fa00c451583ef07be1c3c6b3405780ce023202ac03d145e2144072805501ca03ac517864710a2056c3f187e5011a))) (q (ReplayFast.packedGroup 3 0x21b422d8a7e801f027c00080030ed2002c01f817303960ba407e84ad18621e740028de5000e065c51d886d14fe0074107831080173d4c0018001004609e401f80d90015000e0e580e901ce00a401f8001024a07440e2809f1ea61da4065817302aa1104052846f0006003c00885eb003203540eb80090aae1e7419e850b032e1ccc6cb873f189e31441058c5a80331a3c07e40118af6188411780fc801f09e40778023001701a41a24003807e05cc238802915261da4073809f0006379418d400382aa032c0e7800f044500060e5838b03a2027c7a980010f4e1da40018f8d01d206940ce8dbf002e095c004800502c2) (q (ReplayFast.packedGroup 1 0x404f8f5305d2003c618817303a21da4002801f000e005c41a88ed003a2494006806510ed001e0048007046a027c256819d1bca1fdc2a480151476) (ReplayFast.packedGroup 0 0x98c1f0c7e00fc00581cb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20935 : (runProg 6 (evenMask 217) (s20935,get4 s20935 0) p20935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h72 h76 h82 h88 h90 h94 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s20935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4600 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5615 u124 124),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2303,(R (R Z7086 u24 24) u88 88),Z2303,Z2303⟩,(R u94 Z3219 94)⟩,⟨⟨(R u15 Z309 15),Z5076,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5826 u124 124),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2537 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3420⟩,⟨⟨(R u79 Z657 79),Z5248,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u68 Z1863 68),(R (R Z6372 u24 24) u88 88),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2767,Z7663,Z2767,Z2767⟩,Z3703⟩,⟨⟨Z948,(R Z5455 u102 102),Z948,Z948⟩,⟨Z2130,Z6696,Z2130,Z2130⟩,(R u113 Z2958 113),(R Z4008 u72 72)⟩⟩,⟨⟨⟨Z88,Z4728,Z88,Z88⟩,⟨Z1370,Z5712,Z1370,Z1370⟩,⟨(R u48 Z2349 48),Z7106,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z426 1),Z5116,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6080,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3517⟩,⟨⟨(R u94 Z714 94),Z5295,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1929,Z6420,Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R Z7743 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩,⟨⟨(R u68 Z1004 68),Z5493,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2148,(R (R Z6955 u24 24) u88 88),Z2148,Z2148⟩,(R (R Z3014 u90 90) u124 124),Z4168⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R Z4815 u72 72) u90 90),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1403,(R Z5754 u102 102),Z1403,Z1403⟩,⟨Z2381,(R (R Z7317 u24 24) u88 88),Z2381,Z2381⟩,(R u63 Z3269 63)⟩,⟨⟨Z484,(R Z5162 u102 102),Z484,Z484⟩,⟨Z1733,Z6164,Z1733,Z1733⟩,⟨Z2647,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2647,Z2647⟩,Z3595⟩,⟨⟨(R u79 Z747 79),Z5360,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6548,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2852 127),Z7768,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3831⟩,⟨⟨(R Z1072 u81 81),(R Z5539 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2179,Z6997,Z2179,Z2179⟩,Z3086,(R Z4420 u90 90)⟩⟩,⟨⟨⟨Z258,(R Z4867 u72 72),Z258,Z258⟩,⟨(R u94 Z1480 94),(R Z5789 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z7452,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3326⟩,⟨⟨(R u79 Z557 79),(R Z5206 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1813,Z6304,Z1813,Z1813⟩,⟨Z2692,(R Z7614 u40 40),Z2692,Z2692⟩,Z3647⟩,⟨⟨(R u79 Z787 79),Z5409,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2081 u72 72) u112 112),Z6624,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R Z2908 u88 88),(R Z7827 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3876⟩,⟨⟨Z1174,(R Z5566 u90 90),Z1174,Z1174⟩,⟨(R Z2214 u47 47),(R Z7020 u40 40),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3154 127),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4620 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1291,(R Z5645 u124 124),Z1291,Z1291⟩,⟨(R Z2319 u47 47),(R (R (R Z7090 u24 24) u88 88) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3224⟩,⟨⟨(R u79 Z343 79),Z5080,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5850 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3455⟩,⟨⟨Z669,Z5258,Z669,Z669⟩,⟨Z1874,(R (R (R Z6381 u24 24) u88 88) u108 108),Z1874,Z1874⟩,⟨Z2776,(R Z7673 u108 108),Z2776,Z2776⟩,Z3729⟩,⟨⟨(R Z964 u81 81),(R Z5464 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2135,Z6891,Z2135,Z2135⟩,Z2969,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4758 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1381,(R Z5718 u102 102),Z1381,Z1381⟩,⟨Z2354,Z7135,Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z441 65),(R Z5139 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1659,Z6108,Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨Z719,(R Z5310 u124 124),Z719,Z719⟩,⟨Z1933,Z6444,Z1933,Z1933⟩,⟨(R u63 Z2820 63),(R Z7750 u40 40),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3774⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),(R Z5514 u90 90),(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z2153,Z6961,Z2153,Z2153⟩,Z3018,Z4272⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z5760 u102 102),Z1412,Z1412⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7357 u108 108),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z498 76),Z5173,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1737,(R (R Z6240 u24 24) u88 88),Z1737,Z1737⟩,⟨Z2665,(R (R Z7562 u24 24) u88 88),Z2665,Z2665⟩,Z3617⟩,⟨⟨(R u79 Z751 79),(R Z5371 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2007,Z6568,Z2007,Z2007⟩,⟨Z2870,(R Z7797 u40 40),Z2870,Z2870⟩,Z3848⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z5545 u90 90),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R Z2183 u108 108),Z7001,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3093,Z4468⟩⟩,⟨⟨⟨Z267,(R (R Z4875 u72 72) u102 102),Z267,Z267⟩,⟨Z1499,(R Z5799 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3341⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z5225 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1818,Z6328,Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z7623 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5418 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z6640 u40 40),Z2096,Z2096⟩,⟨Z2912,(R Z7844 u108 108),Z2912,Z2912⟩,Z3881⟩,⟨⟨(R Z1180 u88 88),(R Z5572 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),Z7031,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3175,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4652,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5663 u102 102),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2330,(R (R Z7094 u24 24) u88 88),Z2330,Z2330⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z5085,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3464⟩,⟨⟨(R Z694 u30 30),Z5270,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1896,(R (R Z6390 u24 24) u88 88),Z1896,Z1896⟩,⟨Z2794,Z7685,Z2794,Z2794⟩,Z3756⟩,⟨⟨(R Z969 u81 81),(R Z5471 u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2139,Z6919,Z2139,Z2139⟩,Z2978,(R (R Z4044 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1392,(R (R Z5723 u102 102) u124 124),Z1392,Z1392⟩,⟨(R u48 Z2360 48),Z7162,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z450 65),(R Z5148 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3560⟩,⟨⟨(R u15 Z732 15),(R Z5327 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1943,Z6464,Z1943,Z1943⟩,⟨(R u127 Z2834 127),Z7758,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3799⟩,⟨⟨Z1044,(R Z5525 u90 90),Z1044,Z1044⟩,⟨Z2159,Z6978,Z2159,Z2159⟩,(R u63 Z3036 63),Z4312⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4850 u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1428 76),Z5771,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7399 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5178,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1763 u66 66) u102 102),Z6260,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨Z2670,(R (R Z7566 u24 24) u88 88),Z2670,Z2670⟩,Z3632⟩,⟨⟨(R u79 Z757 79),(R Z5380 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2024,(R Z6584 u108 108),Z2024,Z2024⟩,⟨(R (R Z2885 u24 24) u40 40),Z7805,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u94 (R u82 Z1119 82) 94),(R (R Z5552 u90 90) u102 102),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R Z2188 u108 108),Z7010,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3125 63),Z4488⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z5060,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u94 Z1534 94),(R (R Z5805 u102 102) u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2526 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3380⟩,⟨⟨(R u15 Z621 15),(R (R Z5233 u90 90) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1832,Z6348,Z1832,Z1832⟩,⟨(R u113 Z2733 113),Z7644,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3671⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z5428 u90 90),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z2110,(R Z6656 u108 108),Z2110,Z2110⟩,⟨(R u113 Z2940 113),Z7849,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨Z1241,(R (R Z5586 u90 90) u124 124),Z1241,Z1241⟩,⟨(R u48 Z2247 48),(R (R Z7054 u24 24) u88 88),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3194,Z4544⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4676,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1363,(R Z5700 u124 124),Z1363,Z1363⟩,⟨Z2344,Z7101,Z2344,Z2344⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z5095,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1606,Z6056,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3505⟩,⟨⟨(R u94 Z707 94),(R Z5280 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1919 u102 102),(R (R Z6398 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2803 u102 102),Z7739,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3761⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5488,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2144,(R (R Z6951 u24 24) u88 88),Z2144,Z2144⟩,Z2989,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4789 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z5735,Z1396,Z1396⟩,⟨(R u48 Z2364 48),(R (R Z7310 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z478,(R Z5157 u102 102),Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6144 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3578⟩,⟨⟨(R u79 Z743 79),(R (R Z5338 u90 90) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1948 u40 40),Z6492,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2846 127),Z7763,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨Z1052,(R Z5534 u90 90),Z1052,Z1052⟩,⟨Z2169,Z6993,Z2169,Z2169⟩,(R u127 Z3062 127),(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4861 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1470 u30 30),(R Z5777 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2467 48),(R (R Z7408 u24 24) u88 88),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R Z5194 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,Z6288,Z1789,Z1789⟩,⟨Z2679,(R Z7605 u40 40),Z2679,Z2679⟩,Z3639⟩,⟨⟨(R u15 Z766 15),Z5400,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2062,(R Z6604 u40 40),Z2062,Z2062⟩,⟨Z2897,Z7813,Z2897,Z2897⟩,Z3866⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5557 u90 90) u102 102) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,Z7015,Z2198,Z2198⟩,(R u63 Z3140 63),(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),(R Z5071 u124 124),(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨(R u94 Z1541 94),(R (R Z5814 u102 102) u124 124),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R u79 Z646 79),(R Z5238 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u68 Z1854 68),(R (R Z6356 u24 24) u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2745 113),Z7648,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨Z922,(R Z5441 u124 124),Z922,Z922⟩,⟨Z2116,(R Z6676 u108 108),Z2116,Z2116⟩,(R u113 Z2952 113),(R Z3988 u72 72)⟩,⟨⟨Z1259,Z5601,Z1259,Z1259⟩,⟨(R u48 Z2259 48),(R (R Z7068 u24 24) u88 88),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3203 u30 30),(R Z4584 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4604 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5618 u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2304,(R (R Z7087 u24 24) u88 88),Z2304,Z2304⟩,(R u94 Z3221 94)⟩,⟨⟨(R u15 Z320 15),Z5077,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5830 u124 124),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7510 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R Z5249 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1865 u108 108),(R (R (R Z6376 u24 24) u40 40) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2768,Z7665,Z2768,Z2768⟩,Z3708⟩,⟨⟨Z949,Z5457,Z949,Z949⟩,⟨Z2131,Z6700,Z2131,Z2131⟩,Z2961,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4731 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1371,(R Z5715 u124 124),Z1371,Z1371⟩,⟨(R u48 Z2350 48),Z7129,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z434 65),(R Z5118 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1631 u24 24),(R Z6084 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2594,Z2594⟩,Z3524⟩,⟨⟨Z715,(R Z5296 u124 124),Z715,Z715⟩,⟨Z1930,(R Z6424 u40 40),Z1930,Z1930⟩,⟨(R u63 Z2811 63),Z7744,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩,⟨⟨(R u68 Z1006 68),(R Z5510 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2150,(R (R Z6956 u24 24) u88 88),Z2150,Z2150⟩,(R (R Z3015 u90 90) u124 124),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4816 u72 72) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1405,(R Z5755 u102 102),Z1405,Z1405⟩,⟨Z2384,(R (R Z7318 u24 24) u88 88),Z2384,Z2384⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z485 u12 12),(R (R Z5163 u102 102) u124 124),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1734,Z6168,Z1734,Z1734⟩,⟨Z2652,(R (R (R Z7559 u24 24) u88 88) u108 108),Z2652,Z2652⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z5363,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6552 u108 108),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2855,Z7774,Z2855,Z2855⟩,Z3832⟩,⟨⟨(R Z1074 u81 81),(R (R Z5540 u90 90) u124 124),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2180,Z6998,Z2180,Z2180⟩,Z3087,Z4424⟩⟩,⟨⟨⟨Z261,(R (R Z4869 u72 72) u102 102),Z261,Z261⟩,⟨(R u94 Z1481 94),(R Z5795 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z7489 u24 24) u88 88),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,Z3327⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z5215,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1814,Z6312,Z1814,Z1814⟩,⟨(R Z2694 u124 124),(R Z7615 u40 40),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3649⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5415 u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z6628,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R Z2909 u88 88),(R Z7834 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3878⟩,⟨⟨(R Z1176 u88 88),(R Z5567 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2235,Z7025,Z2235,Z2235⟩,(R u127 Z3162 127),(R Z4517 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4640,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1292,(R Z5652 u124 124),Z1292,Z1292⟩,⟨Z2326,(R (R Z7091 u24 24) u88 88),Z2326,Z2326⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z344 79),Z5081,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5851,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩,⟨⟨Z671,(R Z5259 u102 102),Z671,Z671⟩,⟨Z1879,(R (R (R Z6382 u24 24) u88 88) u108 108),Z1879,Z1879⟩,⟨Z2778,Z7677,Z2778,Z2778⟩,Z3733⟩,⟨⟨(R Z965 u81 81),Z5466,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,Z2971,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4759 u72 72) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1382,(R Z5719 u102 102),Z1382,Z1382⟩,⟨Z2356,Z7136,Z2356,Z2356⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z446 65),Z5143,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R u15 Z727 15),(R Z5312 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1934,Z6448,Z1934,Z1934⟩,⟨(R u63 Z2823 63),(R Z7752 u40 40),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3793⟩,⟨⟨(R u68 Z1016 68),(R Z5518 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2154,Z6972,Z2154,Z2154⟩,(R u63 Z3019 63),(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4827 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1418 u12 12),Z5762,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2397 u112 112),Z7361,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5175,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R Z1759 u102 102),Z6244,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2666,(R (R Z7563 u24 24) u88 88),Z2666,Z2666⟩,Z3618⟩,⟨⟨(R u79 Z752 79),(R Z5373 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2009,Z6572,Z2009,Z2009⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7799 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3849⟩,⟨⟨(R u94 (R u82 Z1107 82) 94),(R (R Z5549 u90 90) u124 124),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R Z2184 u108 108),(R Z7002 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3094,Z4472⟩⟩,⟨⟨⟨Z270,(R Z4886 u72 72),Z270,Z270⟩,⟨(R u94 Z1528 94),(R (R Z5800 u102 102) u124 124),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2521 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3375⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z5226 u90 90) u102 102),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1820,(R Z6332 u108 108),Z1820,Z1820⟩,⟨(R u49 Z2707 49),Z7627,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3666⟩,⟨⟨(R u82 Z903 82),(R Z5420 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2105,(R Z6648 u40 40),Z2105,Z2105⟩,⟨(R u49 Z2920 49),(R Z7846 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨Z1181,(R (R Z5575 u90 90) u124 124),Z1181,Z1181⟩,⟨(R Z2240 u108 108),Z7032,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3177,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R Z5674 u102 102),Z1341,Z1341⟩,⟨Z2339,Z7098,Z2339,Z2339⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z5086 u124 124),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5914,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R Z695 u30 30),(R Z5275 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1911,(R (R Z6392 u24 24) u88 88),Z1911,Z1911⟩,⟨(R Z2800 u102 102),Z7687,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3758⟩,⟨⟨Z970,Z5472,Z970,Z970⟩,⟨Z2140,(R (R Z6946 u24 24) u88 88),Z2140,Z2140⟩,Z2981,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4775 u72 72) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,(R Z5724 u102 102),Z1393,Z1393⟩,⟨(R u48 Z2361 48),(R (R Z7293 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z452 65),Z5151,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R (R (R Z7550 u24 24) u40 40) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3563⟩,⟨⟨(R u15 Z735 15),(R Z5329 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z6468 u40 40),Z1944,Z1944⟩,⟨(R u127 Z2837 127),(R Z7759 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3810⟩,⟨⟨Z1046,(R (R Z5530 u90 90) u124 124),Z1046,Z1046⟩,⟨Z2162,Z6979,Z2162,Z2162⟩,(R u63 Z3037 63),Z4328⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4852 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1437 76),(R Z5772 u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7401 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5181 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1770,Z6272,Z1770,Z1770⟩,⟨Z2671,Z7595,Z2671,Z2671⟩,Z3633⟩,⟨⟨(R u15 Z760 15),(R Z5383 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2027,Z6588,Z2027,Z2027⟩,⟨Z2886,Z7806,Z2886,Z2886⟩,Z3861⟩,⟨⟨(R u94 (R u82 Z1120 82) 94),(R (R Z5553 u90 90) u102 102),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z2189,(R Z7011 u108 108),Z2189,Z2189⟩,(R u63 Z3127 63),Z4492⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z5062,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u94 Z1535 94),(R Z5806 u102 102),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2527 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3392⟩,⟨⟨(R u15 Z622 15),(R Z5234 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1845,(R (R Z6350 u24 24) u88 88),Z1845,Z1845⟩,⟨(R u113 Z2738 113),(R Z7645 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3672⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R Z5429 u90 90) u124 124),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨Z2112,Z6660,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z7850,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3930⟩,⟨⟨Z1242,(R Z5596 u124 124),Z1242,Z1242⟩,⟨(R u48 Z2248 48),Z7058,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3198,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4688 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1364,(R Z5708 u102 102),Z1364,Z1364⟩,⟨Z2345,(R Z7102 u108 108),Z2345,Z2345⟩,(R u127 Z3250 127)⟩,⟨⟨Z406,(R Z5104 u90 90),Z406,Z406⟩,⟨(R (R Z1627 u24 24) u30 30),Z6064,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3506⟩,⟨⟨(R u94 Z709 94),(R (R Z5283 u102 102) u124 124),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1920 u102 102),(R (R Z6400 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2804 u102 102),Z7740,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3762⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u24 24),Z5489,(R (R (R Z996 u4 4) u18 18) u24 24),(R (R (R Z996 u4 4) u18 18) u24 24)⟩,⟨Z2145,(R (R (R Z6952 u24 24) u40 40) u88 88),Z2145,Z2145⟩,Z2990,Z4140⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4796 u72 72),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1398,(R Z5736 u124 124),Z1398,Z1398⟩,⟨Z2367,(R (R (R Z7313 u24 24) u40 40) u88 88),Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z481 u12 12),(R Z5158 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3587⟩,⟨⟨(R u79 Z744 79),Z5341,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7764,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩,⟨⟨Z1057,(R Z5535 u90 90),Z1057,Z1057⟩,⟨Z2170,(R Z6994 u40 40),Z2170,Z2170⟩,(R u127 Z3063 127),(R (R Z4388 u90 90) u102 102)⟩⟩,⟨⟨⟨Z244,(R Z4862 u72 72),Z244,Z244⟩,⟨(R Z1471 u30 30),Z5778,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z7410 u24 24) u88 88),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,Z3321⟩,⟨⟨(R u79 Z551 79),Z5195,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z6292,Z1796,Z1796⟩,⟨Z2680,Z7608,Z2680,Z2680⟩,Z3641⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5401 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6608,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2902,Z7817,Z2902,Z2902⟩,Z3873⟩,⟨⟨(R Z1154 u24 24),(R (R Z5558 u90 90) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,(R Z7016 u40 40),Z2203,Z2203⟩,(R u127 Z3151 127),Z4512⟩⟩,⟨⟨⟨Z300,Z5073,Z300,Z300⟩,⟨(R u94 Z1542 94),(R (R Z5816 u102 102) u124 124),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2532 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨(R u79 Z647 79),Z5240,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1856,(R (R Z6362 u24 24) u88 88),Z1856,Z1856⟩,⟨Z2750,Z7650,Z2750,Z2750⟩,Z3683⟩,⟨⟨Z940,Z5444,Z940,Z940⟩,⟨Z2121,(R Z6677 u108 108),Z2121,Z2121⟩,(R u113 Z2953 113),(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z1273,(R Z5606 u124 124),Z1273,Z1273⟩,⟨(R Z2266 u12 12),(R (R Z7082 u24 24) u88 88),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u94 Z3210 94),(R Z4592 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4612 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5623 u102 102) u124 124),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2313,(R (R (R Z7088 u24 24) u40 40) u88 88),Z2313,Z2313⟩,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z340 79),Z5078,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5841 u124 124),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2541,(R (R Z7511 u24 24) u88 88),Z2541,Z2541⟩,Z3452⟩,⟨⟨(R u79 Z659 79),Z5252,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R (R Z6378 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2769,(R Z7670 u40 40),Z2769,Z2769⟩,Z3710⟩,⟨⟨Z952,(R Z5462 u124 124),Z952,Z952⟩,⟨Z2133,Z6712,Z2133,Z2133⟩,Z2965,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4732 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1375,Z5716,Z1375,Z1375⟩,⟨(R u48 Z2351 48),Z7131,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z437 65),(R Z5125 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1644 94),Z6096,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2595 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3525⟩,⟨⟨(R u94 Z716 94),Z5297,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1931,Z6428,Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z7746,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3769⟩,⟨⟨(R u82 (R u68 Z1010 68) 82),(R Z5511 u90 90),(R u82 (R u68 Z1010 68) 82),(R u82 (R u68 Z1010 68) 82)⟩,⟨Z2151,(R (R Z6957 u24 24) u88 88),Z2151,Z2151⟩,(R Z3016 u90 90),Z4188⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1407,(R Z5756 u102 102),Z1407,Z1407⟩,⟨Z2393,(R (R Z7319 u24 24) u88 88),Z2393,Z2393⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z486 76),(R Z5164 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1735,Z6236,Z1735,Z1735⟩,⟨Z2660,(R (R (R Z7560 u24 24) u88 88) u108 108),Z2660,Z2660⟩,Z3615⟩,⟨⟨(R u79 Z749 79),(R Z5364 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6556,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2859,(R Z7778 u40 40),Z2859,Z2859⟩,Z3842⟩,⟨⟨Z1076,(R Z5541 u90 90),Z1076,Z1076⟩,⟨Z2181,Z6999,Z2181,Z2181⟩,Z3091,(R Z4436 u102 102)⟩⟩,⟨⟨⟨Z262,(R (R Z4873 u72 72) u102 102),Z262,Z262⟩,⟨(R u94 Z1482 94),(R Z5796 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2509 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z5222 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨(R Z2695 u124 124),(R Z7617 u40 40),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5416,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6632 u40 40),Z2083,Z2083⟩,⟨(R Z2910 u88 88),Z7837,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3879⟩,⟨⟨(R Z1177 u88 88),(R Z5569 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R Z7027 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3164 127),(R Z4519 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4644 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1298,Z5653,Z1298,Z1298⟩,⟨Z2327,(R (R Z7092 u24 24) u88 88),Z2327,Z2327⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z346 79),Z5082,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5852 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨Z676,Z5261,Z676,Z676⟩,⟨Z1885,(R (R (R Z6384 u24 24) u88 88) u108 108),Z1885,Z1885⟩,⟨Z2781,(R Z7681 u108 108),Z2781,Z2781⟩,Z3735⟩,⟨⟨(R Z966 u81 81),Z5467,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2137,Z6899,Z2137,Z2137⟩,Z2972,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4767 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1388,(R Z5720 u102 102),Z1388,Z1388⟩,⟨Z2358,Z7150,Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z447 65),(R Z5146 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6114 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3543⟩,⟨⟨(R u15 Z728 15),Z5320,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1941,Z6456,Z1941,Z1941⟩,⟨(R u63 Z2824 63),(R Z7754 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3794⟩,⟨⟨Z1023,(R (R Z5519 u90 90) u124 124),Z1023,Z1023⟩,⟨Z2155,Z6974,Z2155,Z2155⟩,(R u63 Z3024 63),Z4284⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4836 u72 72) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1425,(R Z5766 u124 124),Z1425,Z1425⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7391 u108 108),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z512,(R Z5176 u124 124),Z512,Z512⟩,⟨(R (R Z1760 u66 66) u102 102),Z6248,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨Z2667,(R (R Z7564 u24 24) u88 88),Z2667,Z2667⟩,Z3619⟩,⟨⟨(R u79 Z753 79),Z5376,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2010,(R Z6576 u40 40),Z2010,Z2010⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7800 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3854⟩,⟨⟨(R u82 Z1109 82),(R Z5550 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2185 u108 108),Z7007,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3096,(R Z4480 u102 102)⟩⟩,⟨⟨⟨Z272,(R (R Z4887 u72 72) u124 124),Z272,Z272⟩,⟨(R u94 Z1529 94),(R Z5801 u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2524 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3376⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5228 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1821,Z6336,Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z7629,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R Z5421 u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z2107,(R Z6652 u40 40),Z2107,Z2107⟩,⟨(R u49 Z2921 49),(R Z7847 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3883⟩,⟨⟨Z1235,(R (R Z5579 u90 90) u124 124),Z1235,Z1235⟩,⟨Z2241,Z7034,Z2241,Z2241⟩,Z3185,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,(R (R Z5678 u102 102) u124 124),Z1343,Z1343⟩,⟨Z2342,Z7099,Z2342,Z2342⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5087,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6046 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7530 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3467⟩,⟨⟨Z702,Z5276,Z702,Z702⟩,⟨Z1912,(R (R Z6396 u24 24) u88 88),Z1912,Z1912⟩,⟨Z2801,Z7733,Z2801,Z2801⟩,Z3759⟩,⟨⟨Z979,(R Z5474 u102 102),Z979,Z979⟩,⟨Z2141,(R (R Z6947 u24 24) u88 88),Z2141,Z2141⟩,Z2984,Z4125⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4777 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,Z5725,Z1394,Z1394⟩,⟨(R u48 Z2362 48),(R (R Z7307 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3263 127)⟩,⟨⟨Z455,(R Z5155 u124 124),Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3572⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5333 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1945 u40 40),Z6472,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2840 127),(R Z7761 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩,⟨⟨Z1048,(R Z5532 u90 90),Z1048,Z1048⟩,⟨Z2167,Z6980,Z2167,Z2167⟩,(R u127 Z3056 127),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4857 u72 72) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5773,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7403 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5186,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1783,(R Z6276 u108 108),Z1783,Z1783⟩,⟨Z2672,(R Z7598 u40 40),Z2672,Z2672⟩,Z3635⟩,⟨⟨(R u15 Z761 15),(R Z5387 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2028,Z6596,Z2028,Z2028⟩,⟨Z2888,(R Z7809 u108 108),Z2888,Z2888⟩,Z3863⟩,⟨⟨(R u82 Z1121 82),(R (R Z5554 u90 90) u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2191,Z7012,Z2191,Z2191⟩,(R u63 Z3128 63),Z4496⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R Z5064 u102 102),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u94 Z1536 94),(R (R Z5809 u102 102) u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2528 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩,⟨⟨(R u15 Z634 15),Z5236,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u68 Z1848 68),(R (R Z6352 u24 24) u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2739 113),Z7646,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3675⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),Z5432,(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨Z2113,Z6668,Z2113,Z2113⟩,⟨(R u113 Z2946 113),Z7852,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3980 u72 72)⟩,⟨⟨Z1247,Z5598,Z1247,Z1247⟩,⟨(R u48 Z2253 48),(R Z7063 u108 108),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3200 u30 30),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1366,Z5710,Z1366,Z1366⟩,⟨Z2347,Z7103,Z2347,Z2347⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5106 u90 90) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6068,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3508⟩,⟨⟨(R u94 Z711 94),(R Z5284 u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1922 u102 102),Z6412,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2805 u102 102),(R Z7741 u40 40),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3763⟩,⟨⟨(R u82 Z998 82),Z5491,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2146,(R (R Z6953 u24 24) u88 88),Z2146,Z2146⟩,(R Z3012 u124 124),Z4148⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R Z4806 u72 72),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1399,Z5742,Z1399,Z1399⟩,⟨Z2368,(R (R Z7314 u24 24) u88 88),Z2368,Z2368⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z482 u12 12),(R Z5159 u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1723,(R Z6152 u108 108),Z1723,Z1723⟩,⟨(R u113 Z2635 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩,⟨⟨(R u79 Z745 79),Z5349,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,Z6540,Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z7766,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨(R Z1070 u81 81),(R Z5536 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2171,Z6995,Z2171,Z2171⟩,(R Z3068 u124 124),(R Z4392 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4863 u72 72),Z247,Z247⟩,⟨(R u94 Z1478 94),(R Z5781 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z7424,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,Z3324⟩,⟨⟨(R u79 Z555 79),Z5198,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,(R (R Z6296 u24 24) u88 88),Z1799,Z1799⟩,⟨Z2685,(R Z7612 u40 40),Z2685,Z2685⟩,Z3642⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5405,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z6612 u108 108),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2906,(R Z7819 u40 40),Z2906,Z2906⟩,Z3874⟩,⟨⟨Z1167,(R Z5560 u90 90),Z1167,Z1167⟩,⟨Z2204,(R Z7018 u40 40),Z2204,Z2204⟩,(R u127 Z3152 127),Z4513⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z5074 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1546 94),Z5820,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2534 113),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u79 Z648 79),Z5241,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u68 Z1857 68),(R (R Z6364 u24 24) u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z7651,Z2753,Z2753⟩,Z3697⟩,⟨⟨Z941,Z5447,Z941,Z941⟩,⟨Z2122,(R Z6684 u108 108),Z2122,Z2122⟩,(R u113 Z2955 113),(R Z4000 u72 72)⟩,⟨⟨Z1274,Z5607,Z1274,Z1274⟩,⟨Z2295,(R (R Z7083 u24 24) u88 88),Z2295,Z2295⟩,(R u94 Z3213 94),(R Z4593 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4616 u102 102) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1287 u81 81),(R Z5636 u124 124),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2318 u47 47),(R (R Z7089 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u94 Z3223 94)⟩,⟨⟨(R u79 Z341 79),(R Z5079 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5845 u124 124),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3454⟩,⟨⟨(R u79 Z660 79),(R Z5256 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,(R (R Z6380 u24 24) u88 88),Z1873,Z1873⟩,⟨Z2773,(R Z7671 u40 40),Z2773,Z2773⟩,Z3719⟩,⟨⟨Z960,Z5463,Z960,Z960⟩,⟨Z2134,(R (R Z6887 u24 24) u88 88),Z2134,Z2134⟩,Z2966,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4752 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R Z5717 u102 102),Z1376,Z1376⟩,⟨(R u48 Z2352 48),(R Z7132 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z440 65),Z5138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1657 u88 88),Z6100,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2596 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3528⟩,⟨⟨(R u94 Z717 94),Z5302,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1932,(R Z6432 u108 108),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z7747,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R u82 Z1011 82),(R (R Z5512 u90 90) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2152,(R (R Z6958 u24 24) u88 88),Z2152,Z2152⟩,(R (R Z3017 u90 90) u124 124),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4819 u72 72) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1409,(R (R Z5759 u102 102) u124 124),Z1409,Z1409⟩,⟨(R (R Z2395 u102 102) u112 112),Z7330,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u76 Z489 76),(R Z5170 u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1736,(R (R Z6238 u24 24) u88 88),Z1736,Z1736⟩,⟨Z2664,(R (R Z7561 u24 24) u88 88),Z2664,Z2664⟩,Z3616⟩,⟨⟨(R u79 Z750 79),Z5370,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2004,Z6564,Z2004,Z2004⟩,⟨Z2860,(R Z7790 u108 108),Z2860,Z2860⟩,Z3847⟩,⟨⟨Z1086,(R Z5544 u90 90),Z1086,Z1086⟩,⟨Z2182,Z7000,Z2182,Z2182⟩,Z3092,(R Z4464 u124 124)⟩⟩,⟨⟨⟨Z263,(R (R (R Z4874 u72 72) u102 102) u124 124),Z263,Z263⟩,⟨(R u94 Z1483 94),(R Z5797 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3335⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z5224 u90 90),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1817,Z6320,Z1817,Z1817⟩,⟨Z2700,Z7619,Z2700,Z2700⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5417 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R (R Z6636 u40 40) u108 108),Z2095,Z2095⟩,⟨(R Z2911 u88 88),(R Z7843 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3880⟩,⟨⟨(R Z1179 u88 88),(R (R Z5570 u90 90) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z7029 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3166 127),(R Z4520 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4648,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1304,(R Z5654 u102 102),Z1304,Z1304⟩,⟨Z2328,(R (R Z7093 u24 24) u88 88),Z2328,Z2328⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z349 u72 72),Z5083,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5855 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7527 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨Z689,(R Z5266 u124 124),Z689,Z689⟩,⟨Z1894,(R (R Z6388 u24 24) u88 88),Z1894,Z1894⟩,⟨Z2790,Z7683,Z2790,Z2790⟩,Z3739⟩,⟨⟨(R Z967 u81 81),Z5468,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2138,(R (R Z6918 u24 24) u88 88),Z2138,Z2138⟩,Z2977,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4771 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1390,(R Z5722 u102 102),Z1390,Z1390⟩,⟨(R u48 Z2359 48),(R Z7158 u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z449 65),Z5147,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6116 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R (R (R Z7548 u24 24) u40 40) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u15 Z731 15),Z5324,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1942,Z6460,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z7757,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3797⟩,⟨⟨Z1025,(R Z5521 u90 90),Z1025,Z1025⟩,⟨Z2156,(R Z6975 u40 40),Z2156,Z2156⟩,(R u63 Z3025 63),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4849 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1426 76),Z5768,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7398 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z531 15),Z5177,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1761 u66 66) u102 102),Z6256,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2668,(R (R Z7565 u24 24) u88 88),Z2668,Z2668⟩,Z3620⟩,⟨⟨(R u79 Z755 79),Z5379,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z6580,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7801 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3858⟩,⟨⟨(R u94 Z1111 94),(R (R Z5551 u90 90) u102 102),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2186 u108 108),(R Z7009 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3124,Z4484⟩⟩,⟨⟨⟨Z281,Z5057,Z281,Z281⟩,⟨(R u94 Z1530 94),(R Z5802 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378⟩,⟨⟨Z618,(R Z5229 u90 90),Z618,Z618⟩,⟨Z1826,Z6344,Z1826,Z1826⟩,⟨(R u113 Z2732 113),Z7643,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5424 u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2108,(R Z6654 u108 108),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z7848 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨Z1236,(R (R Z5584 u90 90) u124 124),Z1236,Z1236⟩,⟨(R u48 Z2243 48),Z7036,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4668 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1361,Z5690,Z1361,Z1361⟩,⟨Z2343,(R Z7100 u40 40),Z2343,Z2343⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z5093 u102 102),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6048 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3498⟩,⟨⟨(R u94 Z703 94),(R Z5278 u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1918 u102 102),(R (R Z6397 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2802 u102 102),Z7737,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3760⟩,⟨⟨(R (R (R Z991 u4 4) u18 18) u24 24),Z5481,(R (R (R Z991 u4 4) u18 18) u24 24),(R (R (R Z991 u4 4) u18 18) u24 24)⟩,⟨Z2142,(R (R Z6949 u24 24) u88 88),Z2142,Z2142⟩,Z2986,Z4127⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4782 u72 72) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z5731,Z1395,Z1395⟩,⟨(R u48 Z2363 48),(R (R Z7308 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3264⟩,⟨⟨Z459,Z5156,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u79 Z742 79),(R Z5337 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1946 u40 40),(R Z6476 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2841 127),(R Z7762 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3816⟩,⟨⟨Z1051,(R (R Z5533 u90 90) u102 102),Z1051,Z1051⟩,⟨Z2168,Z6992,Z2168,Z2168⟩,(R u127 Z3061 127),(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4859 u72 72) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨(R u48 Z2466 48),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5192 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1788,Z6280,Z1788,Z1788⟩,⟨Z2673,Z7601,Z2673,Z2673⟩,Z3637⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5388 u102 102) u124 124),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2029,Z6600,Z2029,Z2029⟩,⟨Z2891,(R Z7810 u108 108),Z2891,Z2891⟩,Z3864⟩,⟨⟨Z1129,(R (R Z5556 u90 90) u102 102),Z1129,Z1129⟩,⟨Z2197,Z7014,Z2197,Z2197⟩,(R u63 Z3138 63),Z4504⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z5066,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u94 Z1540 94),(R Z5810 u102 102),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2530 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3397⟩,⟨⟨(R u79 Z645 79),Z5237,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u68 Z1851 68),(R (R Z6354 u24 24) u88 88),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2744 113),(R Z7647 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨Z2115,Z6672,Z2115,Z2115⟩,(R u113 Z2947 113),(R Z3984 u72 72)⟩,⟨⟨Z1248,(R Z5599 u102 102),Z1248,Z1248⟩,⟨(R u48 Z2254 48),Z7067,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3201 u30 30),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4704 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,Z5711,Z1369,Z1369⟩,⟨Z2348,Z7104,Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5113 u90 90) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1629 u30 30),(R Z6076 u40 40),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7537 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3510⟩,⟨⟨(R u94 Z713 94),Z5285,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1923,Z6416,Z1923,Z1923⟩,⟨Z2806,Z7742,Z2806,Z2806⟩,Z3764⟩,⟨⟨(R u82 (R u68 Z999 68) 82),(R Z5492 u124 124),(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨Z2147,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2147,Z2147⟩,(R (R Z3013 u90 90) u124 124),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4813 u72 72) u90 90),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1401,(R Z5752 u124 124),Z1401,Z1401⟩,⟨Z2380,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2380,Z2380⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z483 u12 12),(R Z5160 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1729,Z6156,Z1729,Z1729⟩,⟨(R u113 Z2636 113),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩,⟨⟨(R u79 Z746 79),(R Z5350 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,(R Z6544 u40 40),Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z7767,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨(R Z1071 u81 81),(R Z5537 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2172,(R Z6996 u108 108),Z2172,Z2172⟩,Z3085,(R Z4400 u90 90)⟩⟩,⟨⟨⟨Z249,(R (R Z4866 u72 72) u124 124),Z249,Z249⟩,⟨(R u94 Z1479 94),(R Z5788 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7450,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3325⟩,⟨⟨(R u79 Z556 79),Z5205,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨Z2686,(R (R Z7613 u40 40) u108 108),Z2686,Z2686⟩,Z3644⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5406 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6616,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2907 u88 88),(R (R Z7824 u40 40) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3875⟩,⟨⟨Z1171,(R (R Z5564 u90 90) u124 124),Z1171,Z1171⟩,⟨(R Z2211 u47 47),(R Z7019 u40 40),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u127 Z3153 127),Z4515⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5075,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5821 u124 124),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2535 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R Z5245 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u68 Z1860 68),(R (R Z6368 u24 24) u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2755,(R Z7660 u40 40),Z2755,Z2755⟩,Z3699⟩,⟨⟨Z943,Z5454,Z943,Z943⟩,⟨Z2125,(R Z6688 u108 108),Z2125,Z2125⟩,(R u113 Z2956 113),(R Z4004 u72 72)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5608 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2300,(R (R Z7085 u24 24) u88 88),Z2300,Z2300⟩,(R u94 Z3216 94),(R Z4596 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20935 ok20935)
