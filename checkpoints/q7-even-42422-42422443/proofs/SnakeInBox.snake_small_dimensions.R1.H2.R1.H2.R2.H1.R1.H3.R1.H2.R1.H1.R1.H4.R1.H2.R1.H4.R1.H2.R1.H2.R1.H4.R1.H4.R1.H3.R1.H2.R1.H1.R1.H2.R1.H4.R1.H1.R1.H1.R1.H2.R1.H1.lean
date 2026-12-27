import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 778273) (lf 7600878297068635340824) (lf 778273) (lf 778273)) (node (lf 1459212463387459588) (lf 8043744303011894837332) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 129757338304620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 954848889352650780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192721) (lf 1004413776973873164) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 93468420816916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600842263877932630150) (lf 1080956280485314600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 1116992771199516716) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 14966636582) (lf 6510272597) (lf 6510272597)) (node (lf 16980599019) (lf 107763548586026) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 9150666024534118629430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 876647) (lf 1044932977064927282) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 882806687403638840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 1826971) (lf 116558433779736) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 1135024762163822678) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 97865662087176) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 95668786282536) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410819158163) (lf 1004403881905946644) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 747687703466000420) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662154376) (lf 1080966176089964602) (lf 87970662154376) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 1080977167783411756) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 909820589593149482) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050861) (lf 120958225186866) (lf 17249050861) (lf 17249050861))) (node (node (lf 101715094462601) (lf 7822347307946563190800) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 7896161332227578953792) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 945863681672626244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 6509830161) (lf 9150548914451132366872) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 1004393985495842824) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 828737106011947016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160357) (lf 8855301938875533361192) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241820741) (lf 1004393987374891044) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 7231952429390097743908) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1080977167783411747) (lf 14161436819) (lf 14161436819)) (node (lf 1351829) (lf 7600923345159537033262) (lf 1351829) (lf 1351829)) (node (lf 68725987057755) (lf 13557555274) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 120959433146436) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 85772107743256) (lf 14698127515) (lf 14698127515)) (node (lf 1532061) (lf 117661971955796) (lf 1532061) (lf 1532061)) (node (lf 15638241445) (lf 1004418178912763974) (lf 15638241445) (lf 15638241445)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 85768349777948) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 1004423672310235144) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 107761535320076) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798154) (lf 864780748853870616) (lf 85771571798154) (lf 85771571798154)) (node (lf 129205167055019) (lf 8855392010868080934952) (lf 129205167055019) (lf 129205167055019)) (node (lf 120960574963860) (lf 1004413778584485924) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131065) (lf 108862791794726) (lf 8121131065) (lf 8121131065))) (node (node (lf 86321931657349) (lf 7895891089861657165840) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 864791190456238134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 15839256684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 13556940874) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875768844) (lf 9297915701458217795608) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1441187619047669792) (lf 16643981408) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (lf 3457325)))) (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 188431) (lf 9297978751853001097240) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 9298122900026426048596) (lf 15369674949) (lf 15369674949)) (node (lf 15638241449) (lf 6789032397843495747592) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061028098481635332) (lf 3178857) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 819747494782402600) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513271053890756624) (lf 122604942688268) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507124990184) (lf 108861583835156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035172900632860393480) (lf 1335340) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 954868679756480556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272537) (lf 1004410480183771174) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 120957688315946) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1080943082922672144) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (node (lf 1892581) (lf 105015306780722) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 882806689819557944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 1564815) (lf 131951596797976) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1117024657037197408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 111059801817096) (lf 16846250187) (lf 16846250187))) (node (node (lf 6198790635083801870468) (lf 3195253) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 7600878305864728363048) (lf 57728185999397) (lf 57728185999397)) (node (lf 8043744303020015894674) (lf 891794096455729172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126035163082014898) (lf 97867541135396) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 1080980466318344236) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 1062972119015325738) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 107764488110136) (lf 1056891) (lf 1056891))) (node (node (lf 6789122479188201341064) (lf 7896161305839299887120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9150449853405433495704) (lf 981890278326222912) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7315726437) (lf 945863680263340100) (lf 7315726437) (lf 7315726437)) (node (lf 3424531) (lf 1062957271984472132) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (node (lf 12953329821) (lf 9298140881439586730008) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 14966390792) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957302051044) (lf 8707809033486695284744) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962468516) (lf 116559507521576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5704818709) (lf 12819136548) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 828752499174735908) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 117658683703382) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 131953073193006) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 778320) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 111063962566726) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 9150287705672744402968) (lf 14698111115) (lf 14698111115)) (node (lf 2072769) (lf 136353669906516) (lf 2072769) (lf 2072769)) (node (lf 1062977070777794724) (lf 1044943978019749958) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3244381) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 105563585773596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 1062924286098661384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 115458116829196) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 963877532842246168) (lf 3154255887) (lf 3154255887)) (node (lf 1053944579064422562) (lf 9150548923247225389096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 1004418176631062564) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 120957419880486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108257235077) (lf 9297843639466133225488) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 113261912113206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 950367) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 15838576720) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345243) (lf 10200907800) (lf 14832345243) (lf 14832345243)) (node (lf 12953526433) (lf 138555109113976) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 990907373118521426) (lf 1908841) (lf 1908841)) (lf 3440943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 7600923333064909127704) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1117009263874277460) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 90169080578056) (lf 16712016041) (lf 16712016041))) (node (node (lf 92918464454791) (lf 3309929) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 927833887449907240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 1004393986301149204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 127553281785876) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512712200) (lf 11678277678) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 131403384938639) (lf 14227767340) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120868889) (lf 1004423674323501094) (lf 8120868889) (lf 8120868889)) (node (lf 68727732019293) (lf 801734197529428010) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214797333) (lf 864770299735310352) (lf 2214797333) (lf 2214797333)) (node (lf 101717107875993) (lf 8855419042361449857082) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 990893079265935416) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 2214830105) (lf 7896134288639582126104) (lf 2214830105) (lf 2214830105)) (node (lf 15637979273) (lf 129755190755423) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 10920940896786378424328) (lf 9150404808059149271080) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1744981) (lf 945837291984273428) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 111061680865316) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 119853210615852) (lf 1515699) (lf 1515699)) (node (lf 120410684874907) (lf 14966734898) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 115461069619256) (lf 1007711) (lf 1007711))) (node (node (lf 828750302635278472) (lf 963849491537641488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751532957909018) (lf 9150666030031676768320) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 1044942878508122180) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1044956067614490716) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 864779649611399312) (lf 9150666008041444212760) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1053962173398212802) (lf 1004410478170505224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 864780748316999696) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 1004400584444756004) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 990882085760368676) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 1117012567442522202) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 7896161322331974303790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 14764703807) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 127556637229126) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 7084306412609045069848) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 131955757547606) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 15369314469) (lf 117658213859356) (lf 15369314469) (lf 15369314469)) (node (lf 1071978770998051014) (lf 1004392886252634124) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 9396191244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 24741897609229) (lf 9150666016837537234984) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116164807) (lf 1062954526426628132) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708339384) (lf 7231952430489609371686) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295408773) (lf 702640713149677584) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 891817741525762098) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 127558113624156) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832378013) (lf 83569326522392) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 9150539936938691559502) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 1062964973599031378) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326259)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1826977) (lf 8855301930079440338968) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 981902372954128470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 91268592222216) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 92365419544616) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 14966489108) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 8707691946493453205524) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 1080963977066709046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 16107044908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248285167640) (lf 12819185706) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 14020088513050675347548) (lf 107764085456946) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797321) (lf 9664462864) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 12885688384) (lf 12953526425) (lf 12953526425)) (node (lf 1892515) (lf 1044936275599810616) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 8707908139066776682552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 9150539907251877609496) (lf 2214797329) (lf 2214797329)) (node (lf 127556637982856) (lf 1004384089891045384) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930605) (lf 828737103596027912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 105564391079976) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933397) (lf 1044916484390510612) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250566740) (lf 127554355527716) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 12013838485) (lf 1117024657037197356) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 12348981304) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1134986279256850448) (lf 6107389979) (lf 6107389979)) (node (lf 12550758555) (lf 119860592590926) (lf 12550758555) (lf 12550758555)) (node (lf 7852564517) (lf 1004413780866187334) (lf 7852564517) (lf 7852564517)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3211609) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 7084306414808068325404) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 909801897895477256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 91268860657676) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 1080953530431176720) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 927833888658145320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 1004410480049553444) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147497) (lf 93469628776486) (lf 8121147497) (lf 8121147497))) (node (node (lf 117108257235091) (lf 684626311150501904) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 7822257256844736544822) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 15570108479) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 115462277578826) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 7895963151853741735960) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 1004418179181199434) (lf 15638257863) (lf 15638257863)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 30239321546759) (lf 136349911810076) (lf 30239321546759) (lf 30239321546759)) (node (lf 8781650092016033906830) (lf 1004400582834143244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 90169885884436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706443) (lf 11275624488) (lf 13892706443) (lf 13892706443)) (node (lf 1351104630041640972) (lf 1116988373152940076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 999917328870719638) (lf 122606553301028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 891803991053746214) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 7822176171160722800656) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 963870382258569270) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095471648) (lf 945860937054306354) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 15570206824) (lf 3162371) (lf 3162371))) (node (node (lf 14832345229) (lf 7600842268271616311320) (lf 14832345229) (lf 14832345229)) (node (lf 1663171) (lf 1117005965339394126) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 122609640308818) (lf 16175145191) (lf 16175145191)) (lf 3178809))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 221207) (lf 819738701508034584) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 963886874932985940) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 5460866824533992112136) (lf 16175145189) (lf 16175145189))) (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271053890756686) (lf 945832893937762316) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419347177) (lf 97866467393556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 1080956277062393896) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 102261024309292) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120885333) (lf 1004400584578973734) (lf 8120885333) (lf 8120885333)) (node (lf 16980599003) (lf 108863060230186) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 819734300642869264) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 9298276005921082507318) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 9150666042126304673878) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 101164197019656) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 3506545) (lf 10268844169) (lf 10268844169)) (node (lf 57728185999399) (lf 8855220874082240544808) (lf 57728185999399) (lf 57728185999399)) (node (lf 133604958691475) (lf 882786897200971796) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 8707610890496253411364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 927847087293972544) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 1117005965339246636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398212635) (lf 1004418177033715754) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050845) (lf 127555295051826) (lf 17249050845) (lf 17249050845))) (node (node (lf 88520954912905) (lf 7896134284241535614992) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184553) (lf 954868680561950784) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 990899677946413124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (node (lf 6510092321) (lf 9298122867041077215256) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 860280996443275272) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091621) (lf 8707745983091911983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 9150449844055423057960) (lf 128104447385737) (lf 128104447385737)) (node (lf 7852499029) (lf 860280998322323492) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 828752496758816804) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 113261375242286) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332555816989) (lf 14966931530) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 127556503011396) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 7822122132363240767512) (lf 12550627475) (lf 12550627475)) (node (lf 2072763) (lf 119860995244116) (lf 2072763) (lf 2072763)) (node (lf 15906676933) (lf 990900782491205702) (lf 15906676933) (lf 15906676933)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 95667980976156) (lf 1351717) (lf 1351717)) (node (lf 61028197556239) (lf 1044940126038065160) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771370446980) (lf 10939990040) (lf 85771370446980) (lf 85771370446980)) (node (lf 129204361715851) (lf 9150539916047970631720) (lf 129204361715851) (lf 129204361715851)) (node (lf 117112082825364) (lf 122606553006116) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121032761) (lf 111061815083046) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537345173) (lf 684626314640162832) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 15838576735) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 14093533264) (lf 8658034785) (lf 8658034785))) (node (node (lf 86322065875085) (lf 783709901133545496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253865320504) (lf 16912449632) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781927) (lf 122609103437898) (lf 16577781927) (lf 16577781927)) (lf 3522861)))) (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 778263) (lf 102264782405656) (lf 778263) (lf 778263)) (node (lf 14295801989) (lf 981901273442500692) (lf 14295801989) (lf 14295801989)) (node (lf 16712081641) (lf 6051198663690790535176) (lf 16712081641) (lf 16712081641))) (node (node (lf 9740061028098951421958) (lf 3211625) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100617059360903) (lf 837761893560320040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 860277698713649172) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 111060607123476) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035389073414974177288) (lf 117658683621420) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 96218744414351) (lf 105559559241772) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120885273) (lf 1004411579695415334) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 127554758180906) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 7896161328929044070458) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 122607492825138) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 891813886658396216) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 1826959) (lf 136349643374616) (lf 1826959) (lf 1826959)) (node (lf 15637995717) (lf 1135039055815114848) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 9127460872) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 7822239234749645635624) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929188018558074372242) (lf 1004411578487455764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 101166076067876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570207763) (lf 1116998271643877440) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 1117009263874179116) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 105014769909802) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 108863999754296) (lf 1056879) (lf 1056879))) (node (node (lf 720660063086346376) (lf 954842292282884112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 1080969471202164800) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 1004418178778546244) (lf 7852597349) (lf 7852597349)) (node (lf 3490067) (lf 1044956066809086032) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11074084997) (lf 3195219) (lf 11074084997) (lf 11074084997)) (node (lf 10805780625) (lf 1080947480969609240) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 860285394489851912) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168874) (lf 8707908112678497615880) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7852433429) (lf 11006631972) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 8560172045895129923620) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 1080981569252753494) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 136351119769646) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057749) (lf 1826896) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 13288210502) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 9297861658262689251352) (lf 14698373275) (lf 14698373275)) (node (lf 2072733) (lf 138552693194836) (lf 2072733) (lf 2072733)) (node (lf 1892455) (lf 1044943972181205062) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 10773348921001831055364) (lf 864776896805077020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 105012488208392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 120955675049996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 89620398997528) (lf 5301739535) (lf 5301739535)) (node (lf 1053937981793255562) (lf 8855419032465845207080) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151175) (lf 990882084351082532) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477928) (lf 127554489745446) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295441557) (lf 7084252365015470014480) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1826932) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 950352) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 927825091356885016) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 7896161339924160348238) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 1004423677276291154) (lf 66528037642281) (lf 66528037642281)) (lf 3522863)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 1319063) (lf 7822284261949826400280) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1135023662652194900) (lf 47834057990151) (lf 47834057990151)) (node (lf 9150666052579048063144) (lf 6789140484234552836104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731907719) (lf 3342697) (lf 9731907719) (lf 9731907719)) (node (lf 8486285992611741450374) (lf 954855485616783400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 1004396185324437524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 927841589735833654) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780147877691534) (lf 14362001452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120967193) (lf 1044926379995160614) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366109) (lf 7231952432688632627242) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 113262583201856) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 122607895183416) (lf 1925351) (lf 1925351)) (node (lf 3440907) (lf 1062950674377605176) (lf 3440907) (lf 3440907)))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 2214830097) (lf 927825092565123096) (lf 2214830097) (lf 2214830097)) (node (lf 15570878660) (lf 860264503768612872) (lf 15570878660) (lf 15570878660)) (node (lf 62129722712109) (lf 9127755784) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 101716168335525) (lf 9297978760649094119464) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241820755) (lf 1004418175557320724) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681428) (lf 11006509092) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 786467) (lf 10403094675) (lf 10403094675)) (node (lf 12416606357) (lf 131948912312364) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 12819300408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 120958627840056) (lf 974943) (lf 974943))) (node (node (lf 828750302635262088) (lf 8855401004873196158992) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11585104751532957843482) (lf 9298239982621621616704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 107764958265412) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1062977063193772136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 9298275989428408090648) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 891817738707189768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 81373255860236) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 10939924496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 136350717116456) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 860288694903832612) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 8707908128071660404772) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187332) (lf 131952334995552) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101717107957927) (lf 954858784957300782) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861204) (lf 14765514844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958079) (lf 129755660517446) (lf 1958079) (lf 1958079))) (node (node (lf 18143888187405) (lf 92369177608216) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 136353804124246) (lf 516151) (lf 516151)) (node (lf 108203214782563847118569510) (lf 108864469893190) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 1026913085091496068) (lf 119857237147676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 999912930287337614) (lf 1004393985764278284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186193) (lf 7231952416195958210572) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11745239183) (lf 92369915838504) (lf 11745239183) (lf 11745239183)) (node (lf 59926403964965) (lf 9298239969427482083368) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211661586583) (lf 1062939679261450276) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 828753596270444582) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7822122132367603810436) (lf 756683905188560912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772715033) (lf 9150512902146787754038) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 1004411580500721714) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 129757136912476) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312397) (lf 1080947480969183256) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 963883576398102606) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 1062964968028889170) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 1269911) (lf 9150449835259330035736) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 9150566962934502342742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 747672310303211528) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (node (lf 31338833174565) (lf 1080956277062205480) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605092925651) (lf 801722103908155412) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 7748515297854340235284) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 12483584058) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 16643981356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956256280) (lf 14966669354) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 14020102025498824900700) (lf 108863597101106) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3825410057) (lf 131951059927056) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 131954281152576) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 1062954527768805432) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1062950674914705464) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 9298113859841822457880) (lf 4362346521) (lf 4362346521)) (node (lf 15570878600) (lf 860277697908342792) (lf 15570878600) (lf 15570878600)) (node (lf 13429788193594314408036) (lf 7748461248061741924360) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160359) (lf 7600923341861002149928) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158341) (lf 1062930883168428052) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 129753378816036) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (node (lf 1515685) (lf 1135043453861691436) (lf 1515685) (lf 1515685)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 108864805060676) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 9150666003643397701648) (lf 10537361555) (lf 10537361555)) (node (lf 16845856939) (lf 13825212494) (lf 16845856939) (lf 16845856939)) (node (lf 6778560549) (lf 122608834707526) (lf 6778560549) (lf 6778560549)) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3227993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 92369446043676) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 105012487913480) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 93467883945996) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 756694357796782104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884532266470469812234) (lf 8855364989270316662824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510330671253) (lf 891817740586237988) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147449) (lf 97867675353126) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537312403) (lf 7084234350616960499728) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 15570821224) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067569) (lf 120959835799626) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875818004) (lf 756688306724732952) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564855) (lf 136354072559706) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 1004423676739420234) (lf 15638257831) (lf 15638257831)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 138548935098396) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 1004403881369075724) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 8707601874500905631764) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222791) (lf 954855490918711336) (lf 11745222791) (lf 11745222791)) (node (lf 1351139264859291684) (lf 864791188308672556) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1108007568553951382) (lf 1004396186532397094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 990883185271996454) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 7895963147455695224848) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 9150566945342316298294) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 15838642284) (lf 3187075) (lf 3187075))) (node (node (lf 8117288054694580748428) (lf 7822203197156533583896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1135020364117311566) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 122610311397468) (lf 16712016103) (lf 16712016103)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 221199) (lf 8855256894083166552088) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 8855401042256591503444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 6051162634893771505672) (lf 16712016101) (lf 16712016101))) (node (node (lf 9739988966106397196292) (lf 3506535) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196615) (lf 963856088607408156) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513262256791076880) (lf 1004418175020449804) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153054011731837160) (lf 101165002326036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9346855575561) (lf 1116985077504344104) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 12885426220) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167513) (lf 1004403883113906214) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 111062083518506) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 9664036880) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 116560715481146) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 1062947375842844722) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8560172056890246201400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 1564823) (lf 119856968712216) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 9298276023513268551766) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 3539313) (lf 11342585993) (lf 11342585993)) (node (lf 57727112241161) (lf 7084369471799921393704) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 1004410478975811604) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 954868685058244672) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 963886874261880876) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 1044928579018416170) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484317) (lf 129754318340146) (lf 16980484317) (lf 16980484317))) (node (node (lf 101715094446217) (lf 9150512881256066826256) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 9150539929242110165056) (lf 136902151184537) (lf 136902151184537)) (node (lf 8929278100447367282850) (lf 909834883244310596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 8707908145663846449220) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 10805813401) (lf 981868288093667352) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 9127321608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 8707754990291166740488) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160329) (lf 9298023796645367906344) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820693) (lf 1004396186398179364) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 8117396144929766834212) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1135020366734786638) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 655423) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 129755526299716) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 8043483061248158040088) (lf 14698111123) (lf 14698111123)) (node (lf 16980074653) (lf 14227865684) (lf 16980074653) (lf 16980074653)) (node (lf 15906676901) (lf 990900776048754758) (lf 15906676901) (lf 15906676901)) (lf 3522847))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 7822203199355556839452) (lf 55528357437477) (lf 55528357437477)) (node (lf 100948774286038799349235726) (lf 1044909887320743944) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 111060070252556) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798148) (lf 13087473688) (lf 85771571798148) (lf 85771571798148)) (node (lf 129205167022219) (lf 963862685677174824) (lf 129205167022219) (lf 129205167022219)) (node (lf 990909030104334484) (lf 945860936114782244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 11140726822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117108525703317) (lf 8855121781696298680336) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297895580) (lf 15839518828) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034753) (lf 14764703824) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 819738698689380376) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 122609640030288) (lf 15503777959) (lf 15503777959)) (lf 3359023)))) (node (node (node (node (lf 155655) (lf 3375425) (lf 155655) (lf 155655)) (node (lf 778255) (lf 9150422813661565763608) (lf 778255) (lf 778255)) (node (lf 15369543813) (lf 9150566961834990714964) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803241) (lf 81372987424776) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9740061028098951421956) (lf 3228009) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 864783491727196200) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 1004392886789505044) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 9932767252) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389081661512728588) (lf 10939531308) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971431) (lf 1116998268757737516) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967253) (lf 1004413778718703654) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 129753781469226) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 954865382027067450) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 1004410481391730744) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 8707755016679445807160) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 8191210140627507527822) (lf 138548666662936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13356277897) (lf 1135043453861691488) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 120955406614536) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 819747497601056808) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206032956583854226) (lf 1004413777510744084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 107763145932836) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 14228414548) (lf 5570453523) (lf 5570453523)) (node (lf 133603213631667) (lf 117654187327532) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 122606955954218) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 111063023042616) (lf 1056863) (lf 1056863))) (node (node (lf 828750302635278484) (lf 8855391997673941401616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 32439015923739) (lf 1116998268757999680) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 120954064437328) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 12953329817) (lf 1116976278525444120) (lf 12953329817) (lf 12953329817)) (node (lf 120410416439435) (lf 860288693024784392) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371817700) (lf 1044909888126124040) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155085) (lf 756694357259911184) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 119858042454056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 14966620196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 8707745998485074772004) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046451145187346) (lf 1117010366271782998) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 7822347324439237607470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 14094426194) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 115462009143366) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 756688303235072024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351525532) (lf 119861129461846) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047274567) (lf 1062958376529264710) (lf 7047274567) (lf 7047274567)) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 10773348923200854310916) (lf 113260167282716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813078204559) (lf 1004384090159480844) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 1080953530968047640) (lf 5301985295) (lf 5301985295)) (node (lf 1053944578863022218) (lf 1080956277062631464) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7986667591) (lf 1004423674189283364) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315186360) (lf 129753513033766) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108525670533) (lf 85771570872336) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 12214599734) (lf 35737953558569) (lf 35737953558569)) (node (lf 778327) (lf 1004403883919212594) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 129756465823826) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813397) (lf 954846689523761176) (lf 10805813397) (lf 10805813397)) (node (lf 565315) (lf 954876377143345230) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 1044950575089516626) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 1319055) (lf 7896071238244798824472) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 9150666041026793046100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 738665111048454152) (lf 1925227) (lf 1925227))) (node (node (lf 10268778631) (lf 3244397) (lf 10268778631) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 963862685005742120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438002440724053245970) (lf 12819005460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 9933062164) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 954863187500105782) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664260774) (lf 14630469676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248956272724) (lf 1062972118746890278) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 14020102025499227619436) (lf 828755797709619242) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677893641) (lf 116557896908816) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297241) (lf 116561118134336) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8707809059874974351416) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 4362346525) (lf 9150512885654113337368) (lf 4362346525) (lf 4362346525)) (node (lf 13289160840) (lf 630578720997998600) (lf 13289160840) (lf 13289160840)) (node (lf 68726792478765) (lf 8707664918298619166728) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704933445) (lf 990873288258060308) (lf 5704933445) (lf 5704933445)) (node (lf 13724918087124272316500) (lf 115459727441956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 786499) (lf 12013707411) (lf 12013707411)) (node (lf 1466533) (lf 136347495694380) (lf 1466533) (lf 1466533)) (node (lf 8191345281055680184474) (lf 14966784056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 127555697705016) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 9150548910053085855760) (lf 3959660571) (lf 3959660571)) (node (lf 12550824107) (lf 116562057658446) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 122608700784708) (lf 7315693605) (lf 7315693605)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 756690502258327580) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 1004411577682149384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 90169349013516) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 927831143100301328) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 32438613270539) (lf 138549740404776) (lf 32438613270539) (lf 32438613270539)) (node (lf 121510330785989) (lf 1004403882979688484) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 1044925281288912932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657363) (lf 136350381572192) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 9150539919346505515054) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 14764728412) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 13288505414) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521685) (lf 7600815246673852039192) (lf 51129505521685) (lf 51129505521685)) (node (lf 516143) (lf 138552827412566) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 122608835002438) (lf 16040927463) (lf 16040927463)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 10469769244) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 12818939916) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084153425) (lf 8117396131735627300876) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13892722831) (lf 837761900606865448) (lf 13892722831) (lf 13892722831)) (node (lf 59926403964941) (lf 954858784151683116) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116164759) (lf 1062972118612672548) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200363192) (lf 8117396146029278461990) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 954863183003811894) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 1004413779524010034) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 14764900444) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572181645) (lf 1116976278525018136) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 8855401038958056620110) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 1062972121699680338) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 1269903) (lf 9298023787849274884120) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 1080981565830070358) (lf 14430101703) (lf 14430101703)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 22542605918217) (lf 1116985074618040360) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211795902611) (lf 1004400583371014164) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 8117513229723985657876) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 927843788759089210) (lf 87970662170764) (lf 87970662170764)) (node (lf 1466419) (lf 954876376337989676) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 860285396771553322) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 111062620389426) (lf 16980599021) (lf 16980599021))) (node (node (lf 84626873552489231146975240) (lf 136349106503696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 136352327729216) (lf 12416524441) (lf 12416524441)) (node (lf 1925315) (lf 105015709433912) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 8707773037675025088580) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 6509830169) (lf 963853889584152600) (lf 6509830169) (lf 6509830169)) (node (lf 15570862216) (lf 738665112055087112) (lf 15570862216) (lf 15570862216)) (node (lf 13429734148749317144620) (lf 8117396129536604045320) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 7822284270745919422504) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734814781461) (lf 1062972117538930708) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 11006804004) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 981897979403911246) (lf 12013756563) (lf 12013756563)) (node (lf 1515669) (lf 7822239238048180518958) (lf 1515669) (lf 1515669)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 111063828348996) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 9298239956233342550032) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 945864786217418822) (lf 15906709733) (lf 15906709733)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 9150341751067296202780) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 945830694914506760) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 97865930522636) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 89620398571544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 7896161319033439420456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960574963908) (lf 1004411579561197604) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121131113) (lf 101166210285606) (lf 8121131113) (lf 8121131113))) (node (node (lf 117108525670547) (lf 83572547584016) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 7600923349557583544374) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944788) (lf 15570108511) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067553) (lf 127556905664586) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875817996) (lf 8855193843688383250456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564847) (lf 138553095848026) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1044946171204460618) (lf 16040911047) (lf 16040911047)) (lf 3375405))) (node (node (node (lf 22541129293831) (lf 3260771) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 9150512887853136592924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 1004411577950584844) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 91269397528596) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706439) (lf 963862690173468712) (lf 13892706439) (lf 13892706439)) (node (lf 1351139264859291660) (lf 954863182198259756) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1108007568553853078) (lf 11140587558) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 97867943788586) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 756683908678221840) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 1116992771199860790) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 1004423675128807474) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 828760193340211250) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 7084369463003828371480) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 127556167565416) (lf 136904835915945) (lf 136904835915945)) (lf 3277113))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 778267) (lf 9150404799263056248856) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 9150548947436481200212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 76974940848136) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9740061023700435124228) (lf 3539303) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100616656707719) (lf 783718697226567720) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271052884099088) (lf 1062926485121916940) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361882121) (lf 1134999476013858856) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567594852366) (lf 927847081589604396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967255) (lf 882796792805621798) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 11409162282) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 954842291477250064) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 12483035194) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 1062972119552196658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8707746009480191049784) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 1826967) (lf 10201333784) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 1117012562409160794) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342651529) (lf 3178869) (lf 11342651529) (lf 11342651529)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206034056162730178) (lf 891817739512496148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 7453250307880231714852) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 105564055797824) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 116554675683372) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 1062942977796333610) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910172) (lf 11946328114) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 101715631349897) (lf 9298086833846011674640) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614182553) (lf 963875879816708160) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876069) (lf 1004413780731969604) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 1044942873474957380) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 10805813393) (lf 9150566928849641881624) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 12818907144) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 1062924286098538504) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 828755251310133384) (lf 113260972589096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7852433477) (lf 11006369828) (lf 7852433477) (lf 7852433477)) (node (lf 16712130775) (lf 8707691955289546227748) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 116559172075604) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 11677728814) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 1564752) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 13154287684) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 702645111196188696) (lf 12550627467) (lf 12550627467)) (node (lf 1581213) (lf 131955623329876) (lf 1581213) (lf 1581213)) (node (lf 15369543845) (lf 1004423676470984774) (lf 15369543845) (lf 15369543845)) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 10773096719422698307588) (lf 100066027552796) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929465358) (lf 1062954524547579912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 9395896332) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 8855401018067335692328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120960574849172) (lf 945846088077295652) (lf 120960574849172) (lf 120960574849172)) (node (lf 136905775456441) (lf 115459861659686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876933) (lf 9150269686876188377104) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 9298023804341949300790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 1564788) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 15570108496) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361549) (lf 864774695634173976) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320480) (lf 138554572243056) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9076870068535266164902) (lf 14966227024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408175)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 86441664369572614215221262) (lf 105563317338136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 1080980466318442580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145129) (lf 8707529810309797806088) (lf 16175145129) (lf 16175145129))) (node (node (lf 84122371432583) (lf 3260777) (lf 84122371432583) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 11274649640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618214931) (lf 747678908379611156) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663525096) (lf 120956211920916) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035389081661512728584) (lf 13087014956) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384971407) (lf 13825065004) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510256153) (lf 1004418176765280294) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 11409457194) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 105562780467216) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184567) (lf 963872581281824826) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876163) (lf 891817741928415288) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 945857082321141816) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1318945) (lf 7822347312344609701912) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 122608834625599) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 8855256902879259574312) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8929206034056095482002) (lf 122605479264276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 108862657576996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 1117010363385823276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 12819251250) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 12348686392) (lf 1007727) (lf 1007727))) (node (node (lf 828746454143238280) (lf 9150539902853831098384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67623924949035) (lf 1135012667535917120) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 1004423676336767044) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 990907374527807570) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 1134990677303361560) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 1004403881100640264) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554573168868) (lf 1062924286635638792) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 24740152582155) (lf 89619861700624) (lf 24740152582155) (lf 24740152582155)) (node (lf 1044936279962452104) (lf 11275075624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132995510293) (lf 860285396368900132) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 882795694703280164) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981044251920580612) (lf 1080983768276009050) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 14966997074) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 120959567364166) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 6715371531134182948888) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 14362083414) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1062958370959122502) (lf 7047274535) (lf 7047274535)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 11342749829) (lf 116558702215196) (lf 11342749829) (lf 11342749829)) (node (lf 131405532684431) (lf 738667311078342668) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956875) (lf 1116982327987077144) (lf 9731956875) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 1116985074618466344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038389123694614) (lf 1044940127917113380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140754200477880) (lf 11141021734) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295474325) (lf 7822122127965194256400) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 14093811794) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813389) (lf 963853888912719896) (lf 10805813389) (lf 10805813389)) (node (lf 581699) (lf 8855392031758801862734) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 1044950569250971730) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 1564833) (lf 864774697781821464) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 9298276022413756923988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 8707601867903835865096) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 3260781) (lf 11342520455) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 981877083783659560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 9932890132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 828743700665794580) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 100066497658934) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664260750) (lf 786476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549291054145634328) (lf 122606687518758) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14020102025499227553884) (lf 101167015591986) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3825410069) (lf 117657408552976) (lf 3825410069) (lf 3825410069)) (node (lf 12953526441) (lf 119859653066816) (lf 12953526441) (lf 12953526441)) (node (lf 1892547) (lf 1044940129259290680) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 945857084602859576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 6509830173) (lf 8855392002071987912728) (lf 6509830173) (lf 6509830173)) (node (lf 127556637982856) (lf 666607518017028104) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930661) (lf 7231952413996934955016) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447402149) (lf 8855274917277769089064) (lf 128104447402149) (lf 128104447402149)) (node (lf 7852433491) (lf 1004423673115541524) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101522781798484) (lf 120957285662756) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 1597536) (lf 14161191059) (lf 14161191059)) (node (lf 1466517) (lf 138546787385388) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 129754720993336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 1116971880478933008) (lf 6107144219) (lf 6107144219)) (node (lf 16845856947) (lf 117661569302606) (lf 16845856947) (lf 16845856947)) (node (lf 7852564549) (lf 909835982755938374) (lf 7852564549) (lf 7852564549)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3178841) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 6715371533333206204444) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 909832137216704520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 6789140486433576091660) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 89619862126608) (lf 86321394720907) (lf 86321394720907)) (node (lf 58827831877675) (lf 7822347321140702724136) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330785941) (lf 882810541331480612) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 1062939679798427684) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 5756068777307456864272) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 9298113871936450363438) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 14967079004) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 13556645962) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 7822176175558769311768) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 14630518874) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 122609103142986) (lf 16577798375) (lf 16577798375)) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 131951865233436) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 14966423564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 828739305035202572) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 11745222795) (lf 11745222795)) (node (lf 59926403915789) (lf 95663954444332) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 105014367256612) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 8707691956389057855526) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 7600815242275805528080) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 9150539923744552026166) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321745) (lf 122607492530226) (lf 6510321745) (lf 6510321745)) (node (lf 1157563659344281792) (lf 129757942218856) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 14832345237) (lf 95667712540696) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 115461539659858) (lf 136905372803303) (lf 136905372803303)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1564827) (lf 113259898847256) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 1117010363385905238) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 93467615510536) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342520453) (lf 3457393) (lf 11342520453) (lf 11342520453)) (node (lf 57727112241189) (lf 1134999473395957800) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 828743701672427540) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 102265520914490) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920815357227327522) (lf 113256140750892) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 1004400584847409194) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 11946033202) (lf 16980599005) (lf 16980599005))) (node (node (lf 84122774184073) (lf 138548129792016) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 9150512907644345892928) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 122607895478328) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 8117513256112264724548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 4362346513) (lf 8855401009271242670104) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1004392885984198664) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 8707691939896383438856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 101716168319113) (lf 864783493874843688) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327135158293) (lf 122605479559188) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 8707664933691781955620) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 113260637192270) (lf 14161240211) (lf 14161240211)) (node (lf 12416491669) (lf 7822257252446690033710) (lf 12416491669) (lf 12416491669)) (node (lf 53332555817045) (lf 14966898758) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 13153992772) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 7084252369413516525592) (lf 12550643867) (lf 12550643867)) (node (lf 1581243) (lf 136353267253326) (lf 1581243) (lf 1581243)) (node (lf 15638241477) (lf 945864779774967878) (lf 15638241477) (lf 15638241477)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 10469343260) (lf 1400995) (lf 1400995)) (node (lf 61028331806795) (lf 990866691188293640) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 101164465455116) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 107212584615960) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816082649227) (lf 954855486422417448) (lf 102816082649227) (lf 102816082649227)) (node (lf 990909030104334484) (lf 909817291058266148) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 107763280150566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295408787) (lf 7600743184681767469072) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418967) (lf 7822284278442500816950) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510666338460) (lf 15571083368) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067521) (lf 129755928952906) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164980977407000588) (lf 9150341748868272947224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 16107044960) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1062960575552520266) (lf 16040911015) (lf 16040911015)) (lf 3391789))) (node (node (node (lf 22541666164741) (lf 3309923) (lf 22541666164741) (lf 22541666164741)) (node (lf 88859811120682653817520134) (lf 7896161312436369653788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 909804096918732812) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188991568) (lf 7231871355800711905300) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892968591) (lf 92369916264488) (lf 13892968591) (lf 13892968591)) (node (lf 1351139264859242508) (lf 100062001020972) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 9076798001593970114710) (lf 12819152934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 101166478721066) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 8855193839290336739344) (lf 14429659287) (lf 14429659287)) (node (lf 66524279021593) (lf 1135007169977778230) (lf 66524279021593) (lf 66524279021593)) (node (lf 827427) (lf 1044940128856637490) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 8707691962986127622194) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 100065759117336) (lf 270351) (lf 270351)) (node (lf 1459221260487139394) (lf 9298239990318203011150) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257833) (lf 129755190820972) (lf 15638257833) (lf 15638257833)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p35994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ae1fd84aa9cff132c2638e7ea2170f740798ff6a1ef05fc87b510984b6012c872858901c9441e12d85db2106004c14a5105846a06d40ed47bd90321ef2881c24b03514406286850315c928f6288850d0a0628f2552c65b0cb216924fec3db02fa0d824e7c9fd154a27441b889ce954b0df41bb8aa493fb0dfc1ba837b13f943fe2ed8612a1fb01b487dc049015142ce2e390b2a1f31cec3a18726a1df0fb4021814f216a1012255c6a709552ac655890eea1ef15cc367842309f943d62b98fcd21ca1b3c27e4f6f9e8e3a5425e8f6e8957050425550f387f218b42d24b65809601b40544ab196ca0de41b78ab096cb2b0c1b98b64a1e3016420750ef940e277c1b68a1aa1db04dc25650eba1c64392874c01f0151439e67684b319d143960368294894f15c42b984a6a1c7178c2ef87548643096419050e187f604dc25550418ede410286fc3fb095543762e280e4a1b7173403085f101124366448878f90da1e3a7b0cf551ec211747b550d784ba176c1484feb81d20f4c32a87670902415433e87e59fd61f9286ac0e90611434e31680c905d90c661ee8318a1a316b42f84f9d8c32186c7ce46678cce198c2d2440187da100216dc2f505b5433e2d684048567096c1598365052d433671181071cbd432e74281951c4543263a187390de5431e5ec8be70a822f7a862c17f09f5430e01f84068fb7084410d81aa880f16cc20342db8b6618641f68257015e00fc16d87db080d208e4368822a183084410d81b0a17f04ac02084bf200e42f6800814ea17721b43d950b986fe1ad285bc3ed03ae403481d90b5904a1ed640587b4a16701640724fcd8bca3f32858c5bd0bb6418a857c65507aa03a418350ad81e604721f3c75d079e090c1f350ab8caa18e433d50a98ebe0f92853c5690ece12042bc50a587da16cc20150a38b6a186412b80af202a0b64850cfe70f8d427e34b84cb0252053c190909d8fda1eb284dd0630eda1d5284cc3f70aea15cc21450978dce1ba43aa5095832a132c0a75093816a0b62848c697099604a435b8ff106451fb645b87ec82432c5c31c8be28237048410a811aa11f06547434fa9a11e16e42da8fa8a11f3b342d88ece83673ab414e8ede835f06bc10981b2a11b05ac273508b828212ba1a6c3d30699422601c8403010a421e3c5881ca10b14042848a20a10717040724fb5879e3ed2840c039080541fe1fb807301fe10a2788c25704b23c4283ec3531f9941ee2808509147541e62e0907780a2039283ac0bf08a541ce2b9864f005e06ec1165071890211ec4c9506f901a41b646387e4a0d70654834ce79053a39f2438c8710f7322fc3dc5067849a41960bf81b0a0c71c0437f85a4a0c3093c82fc0f3023d41767598ee5053a38aa139c6250cd5039612d827281c3038400a80e485270974149505b817e11527e6c25d1f990fae1eb8773071e0faa82cc3d707d5415e32a867ca0ab195413b830888eb15d407f8474a0a702fc22b50518e0a127c29b504f8b7a1884324504d8ad2090c7da85792097205443ac87710e941261e982770caa0c24104834ea08f013c098802ea08b05f4126838d0361410e1ec870b208319643aa503f8bf61baa81ec0f3049e045a81dc4d30252054281cc37906e62d6a135c5af04d540de2e88067083540d612581b0a0673ee4818c087205f1f243c5c8b90f1540b632f868a8deb122c26e46f18dea1cec378502b84a609aa814c8950f95409e389863ea04b1dec40d50238e4a192a80ac253007a4052810c61905ea18f23d8c24503591e0e41087830f62054280fc0db03c607ac116501d877208b280dc4030c7e406640f889591622252808c1ef022a036a3edd0110fb5405e3c188ab0d6d405617b826ca0271b4c0c48364906720cc808c8b71035403e41988b70f8d09a601f825705e216ec134419f8346067c116500d8b6e010c2698406a0171a0c3408754a01312fc0958150a00f16e413650058da6062427d500382a240063e68fff91321ec27fec65d0d153fee10a821306321d2c1b34ff98c46169401482ec9fef197c18c4ff58e0614da7f9c0bd01b53fbe1fc8fee8d1f176c15d835500ea0a52344c6890e7a1a3a7f7c62d01921152099c19b0dc2259a003c007000a3fba098c133026208b27f8c7ed116e229a23ac66908e93f761ee8316801315d43348478800700240018fdc9fdf1a5c1904fed8aea11d23eac7d5105f21b44174feb918e226a413c8b710651dee3bd88269fd3209c45b88889d4f186430b8ea69fcf22dc3ed4fe5905220d27f1c17f0459213e3c1884e9fc3173420c488b8be21dfe3bf888a90531dfc4144fdf8dba39c27eec617088d3f6e36e85f086270f7418947d3916e1f4a7ecc5cf0be13f5e43987a391421e8a327c183030e00ba325c64f0b16192a7eac185030200ba7e9c57101ea03c401784a10a6e14d431484549fa305ec0bc802e9f9f1a2c2de868c9f9b01e414a48bb9002231c45d4fcb879e0f9a7e4c0d102113f1e72d82f71e193f1672a8ebb05ea3a927e1c25d06160b9a7e0c2f71ce13efe287850d0a0229024d4c9af1356141c4d44fbd94562f842848bd29f7709140be81b09f73094c1344fb79e4a19c47914e5180e201d41164e0b80a6103a702c3ed09921002701ce051c0600cc01b8e509c073814705803d1c05381601a803b008238127dac24307c9) (ReplayFast.packedGroup 6 0x226c836880122d60c1a8c9c1cb0e1a14e28c8c41d08e5463e20e84770cff1d2c27e46798cfe1cac33c518d846a462e3b48fcaa3131e9440a518781e63f728c2cfcb05fe1f8440951838ed63f2a438d0a710e207728c0c0f322c5412e3b58fcb209615e28bfc17d035945f6442867ca2f706d40ee517987fe45de89186b8a2eb02fc07151738e0614e28b8c817114945be3bc881aa2db131c794516b840a0eca8b4c57922cf21d4451516590721e728b1c65f1fb945863348fdc9edf195c1844e9b9d363dba8afce25098e38ca3d3c10f0f4e19f28aec84f10411e064408780a2b71be42925159844606c28abd0a71fae043a8aac2a51d71454e41187aaa2a3092482c514f80d201ac11647858f0a1eaa8a6c5d9229716f43095135849a416288ec20f10fd1e9e3d388a4a1eb197423b50eb803a02a286ac5b7224d433e2de90fea17f197434250b7883a13f2858c46d085142ae075810ea153197434650a39d5a16dc75e509f9c0e38c417a8e1ea12b010c89350938cbe0c52848c8010761422671885b31c494206441871a9fa703bc7e9431187ba0c4280fc04f203d0ace1598292a0370fb480d431784ba0c5a826c25d2269410612e90eaa07f0964848503b84b2427a813c3ed2111404612e911ca00f097487a4ffb806a42527fcc75b21553f8612f8ff89f9316c48134e05879e4132558c2331f91232e01c90ce91931c04820440f87f2103a463c3d521a923164e78ab0917f097485848bd879e42a245cc253217d101e1f68406916f0bdc85148b387da4202458c043216d22ae30d909291431dd4345489f842e3fea44cc3ef1fc1221e020900684d7094c1354877808e4042436c04320752196362903e84cf094c133430787aa0c1a16ec25705b90b6612b82d88af315a42bc441587de105220dc3ef08350d3e1e9834e84ff095413f427d84aa09f2140c25505010c261ea8308860b0f54182444787e2111a1a8c3d306a109b6129826c86470964191431f84b20c7a1f2c3cf07c90f8e1e783e287c30f3c1f0440387da100a40cc0431c090ffe1f683fe892b0fcc24a441787de105a20cc3ef083112461f9849089270fcc24944678ade119a3d4c8190f51205e40c88169013206440447f790321fda3f5c8190fd51f8e40c87e28f4f20643d3420f90ee083a097c877025d1eee43b87ba907721dc41d480b90ee21923d2c8770f49004640580108fa3202c3e8479b90161e6a3c8c80b0f211fc640587f08f0b21b43c2484590da21123ccc86d0f3121464368850910b228444f47e191421f8243dc8b310f51e1e459878690ab22cc42a4883917e22f2430c8bf10c1200e45f88028fbf22fc3ef487d918e21f23c9c8c70f25217e463885e9073231c41c4801918e20023f9c8c70fe5220644c88aa90d72264435485d913221723fec8990ff921a64588868908322c44204837916220da3cbc8b10f2d216645c8858907f22e441f47fb91721fea3e1c8b70f851de645b8778909322dc424473791961cda43fc8c90e6d21f646287368ba7221c2e9487b9106174a43cc8850ba5161e43e85868f8b21ec2c347c390f2161a3dfc8810b0d1eae43f8586841f1f0c10747a98f8a083a3c9c7bf041d04be3d5812e8f0f1ea409740b78f2602da008c78700211e163c280108f031e04008477d8efa00423bcc7790021452602b84db22810ec61e883b087670f441d945278ad6149a292c56b0a4913be2b684ee88cb15bc23244698ade11a2222c3f1088911261f8844888870fc4221449787e6125a88dc3f52235445e2b89116a2130ad48845107856e441a7fac5711fe92d9615a8b64a1cb09748724e0b87ea382a878c3f521e143162b990c4a1e7097c87950ed87f643b283ec5e520f9429e12090a6a28f1dac7da5145849e42b283ac3f920e9422e353908aa0a70fe4829500d87da403280ac5b52029416e1fc905aa06f0fbc81b50518ae241427fbc3dd1fed0c561ee831486370f7418d44798aea11e2173c25f05cd0bae12f82ea85d3097c174514387f2382a299c5710a6545061fa840e88b30fe422c445387f2114a228c3f908a111ce2ba847288e315d423844778aea11da1b1c3db06c50d9e1ed836686d30f6c1b443bd87b20ef214ac25d05290a4612e8290852f097414b42ed84be0bb27e1c0c11f8512be1fd84ae89530fec254428f84ba0a3a27fc57309fd13f62b984fc89f715cc27d436187b60d821b2c3db06c90cbe130832e85df097c177442987ee10a222ac3f908a9115e1fc8456895b0fec25644f78ae613da27cc57309f114ee2b8853a8a6f15c429b45358ae214d229cc5710a71444e1fb9112a21f0e54887513f8b8a41da253c3fb094d434e12f90d2a00b15cc802501387b6404a347c25d0d1d44f632f868ca277047c89cc071052544de45386b48f6f22cc3db4317851e0a542ef8316a26b3f3414a85db087144ce18980fb01e602a23e0c7c1041d44c60218404a25f42d420247b390da1ecc0a747d991661f623fac8b30fe944b67f88320a257197c34351298496047a893c6b5224b1014891c8231159448609490eea23f42ec456511d80e24444149511b8b86103a88cc6410c86169288bc1c91fe94456036807908710c463aa83110459444e03c85e50851444607d80f7005d10161f68404a21f0f6c364817d06c9443655286849d3712dc26584c71d35)) (q (ReplayFast.packedGroup 6 0x4c1a991c41b092a213e427882ca64316bc8f0d1e104d54c7e01b826aa63b1424613531b844a085c98cc16b03554c5e2dc902aa62b007406f53138a16144c4d85311936a259c28489b6a61f40bc7dc53098e820f6c3a783d726114c362b780ed041d4c2e9808d3ca6131bac1d453078d2e4baa982c8510f9d4c0e3c480889af313a486f8d78a6030f6c1ee8d9d8bca01e414b4d979b2e1b8c3708dfc9b2f365c36e8d9ca5ff182c37552fd8b26007414b50538c42414a06ec01d01b94bee3e387cf0f96209c3cc8895088e034c23f863ca5f3066c04452f78b7e452297ad1ed04d94bce2e68414a5e314a482952ed8f9e42ec97652ef8e4a07e41e652ed832e053a975c6dd09961ad2974c6dd0d694b9e2698404a5cb073c38783cca5c7142c24a52e187b20f6c96fc1410d4e0cba96ec5bf1c15099e133879701a54b6e387864496c72ec41bb8b62a5b31fac39b52d787b20f7496352d58326436a969cb0d06de2c02968c3d907ba473a967c69702524b3c19087ef0fda42ec453814f06fa1ad2967c37106de4b2a966d11f029d42e634b8129259a0c843f787ed2176229c85c814ea59b0dcc1ba92cb829e447c35a47978f2e1f2a964c0a708794b1e05e82e6a00301040a7900120554b163a0874f0de54b0e2e690d0a5831a740968494a57f1d043a786eea57b09b495dc6b5257322043e652b7809a450295ac6970d694ace3a0874f0dd54ac61d0816b03594abe1ed83dd255b01b414752ab8caa19ea954c3d10df621f2953c7f3101946ae11f91aaa54b205c39b46a584be097418a46a18d4a1a82951c6fb0e2d4a860208266a53f188c322529d8e761d2c343529b806e0a9c2dc929981124a5e817902aa52b421c200529383961c3429b52918eda1bba04cc0ef01e200ba047c099011e00ba947cab1231346241f243b1836a1bec1d852598eba15042bc51458d8205dc1a75061849e0f5c079914520c23f74189873d20b20f1c1cb9258a51b1fd4402528b877e0bb2944c2a71d714a1e2dd8404a50b0e6c3b99058a50715045ed5211a3a206d4908527f9d760aa47bb527b9c463cd41558eaaa0c30f1c12780f3228a02f493f830d04be49ec1c2923120b21cec1df82ed0b3a4a040239060984b144c2848c24a5033f54017832706c949fe1df91c0a4fb193c27e527ba4f6451405e80f3077e47041768593052a004c071527b814a4182823c0bd04be411a93cc0bd01c549de2858c20a4eb38fc0ca8e98a4e70ddc0ba86bf069d49c673682f71d7149be72f82f71d5504860908bde9f3349bc7cc86e11f6549be36e86e31f3549b628585111805272e2a089caa4d73af47e08f7aa4d3144c7de413f827e04ec11652678942158a932c49909ed498e516854f138149860af802ea4bf0cdc0d6525d97c2289c2888bc497231bec37c8b90a4b70e5c39e9058a4b30e1418b92578026007407141bf87b206fc11651f381fa19748f952558e721c1c3858fcf0b49494e5f8847d135d47d60b281aa97fb0bac33091f4937711ec5df49a5934a30a44dd847d17f926964d2848108fe2fe24d2c9b708f62692928c66901fe11da927d1230d6149361788cc8a49710b421582caa34b0b4c8d25249885a10ac16752478766490c7e5518385a61bf40dc9183248b0ecc921c803101d490605e923aa4034804201523f81ea48f6052811ea477188c17547e18caa0b4c17e87dd0fc241b4409830703fe462a91cd06f060d48de1219182a46b183c3445233933a2f842408be4a42348440ee4fd781d608cc23e91d31fae0432918c0fb05160c620acc15902d200ba917c04701b548b624c84faa457017c13f52198cd24862914c31304460da2913c62b05d9080e10183b2a44b1be438b5223a422076a910cbe10a9e29e290fc18909f948768888318a437088c7ee521981fe0c6290bc47521a6458290ac1770d8244728b2d165021d484e10e8fec8f7b1ef40ee52118f76201a461c1b50df6230c0ee520f8b5a100a7f9c04f1fe548360bf90b6a417087429c52098efe1f12903c4992009458607f9160a40b1e6c41252038e5e1c5a900c5f123ff1dfc40e51fd80a6446a8fdc049229e00ba8fcd14f015147de10e811ea3eb18b47f6504b8486412a8f9c42108ed47c67e581dd23df1eec40a51eda37e1012839c0d920e506ee0dd81bd005d47ae13a82cca3d305fc27e51e7882211a28f2c6cb0ea91a863508754a3c7195c18351e18be2477e3bf87c8a3bb00fc06a51db848a06c28ecc4990a6e475e3a184faa3ab1d7c7e551d38a9e1d742bc51d1836a1bec1d951cf8c460ba27f1c5731fc547363af91c8a3971dd434651c99f961c5c8e3c883101d47160b08155005d1e5606a85f10efe1e528e1c4992189470618983190cc60bb28dfc7d1104946f6836879ca377088c0d451b99faa0d9a8dbc0a5023521ce2a787a290e31c3429d47a3846e120406890a710e221cc10287a3021946d629d8539093215928d9c24b022d46c6240904aa35f05f41b251ad809e03728d5cfcb231204328d4c0f1023d230e38b87bd8f7a230a854c60f2151469e07a811ea34b06e437e83b2a347085411181aaa34305f41b3519f814644a28cec06d0525466e1798ed8a33303d423b868d085e047a8cbc5db052546568c48fcaa2d7070429c4ff9843a0462460c80b118121c611b887091371bec7fc865505a6) (q (ReplayFast.packedGroup 6 0x335c3e2804505364bb48155029866234ca7f2c05f0326020a7e4c29b1a6537de26384b51bed37fe36f86b49bfb47b41354df185ee3ee26f6c6191f91377e28f84489ba740a431e4d8f80c2363a6e6c5cd1b8719c42f74dbd85e634626d8c0871b3743642f74d978dc617c26c7c45d083135fe41b888c9af317342f74cff9fca111a62dc12b029d22660cd929a8f8b33fc1ed83dd18b61f1486b82b7057a226469b8d79008a00e461d4d7987b60f7486b82b7199216ec1ed83dd0bb60a5c02e90d705320af481587cf0f1e4be46234cf183e6038a66bc12b19ad33be0cd8c6299af4b846fb4cc3807210148438086994f0114661489987b60f7486b82bb1a651f1662d8cff11321f123d5c82f0f55226644c93010871319e34b920898a70ddc1be8afa9897164c3264c4380260392619c3d907b60f74465c2e925fa0b9a44cc2b5255d1f1662d87c5113216bc2d68cd6913336c42dd8cee8f8b1f146ad48938b2619123e2ccff18b633243e288931afe0fb4022889920561f1c3e787c90ef61e3c411877f1866232c25884d3099a310c62590d118a601846bc4c5399fe4c0419e8ca698974c042e68d3c98874c041ed83dd1886172c2e682971b1e329c6e1801300ba007c94d818d03ee05ca621cd9721a130ce3e28cc9008a226481587c90efe0f6c1ee8dfd186601b414b85890b2633c42f74c33a602314c36e8c66913301141f6825307b20f6c1ee829905560a3c14892af1bfe37f4009801d0b12164c62582ef0d2e310c61987c70ef61f0c30d889898670f641ee82ef188609b4178864d18660f2c0714d7f98b634da678c66d0c9131ae336864a912733fc62d8cc918d633c444987d1205601146d94c6b85320aac9578c6a99e333c462d8db299e333fc9808dd30b9a17bc67f8c5b0f8a33242e6804520561f3c41184050f1e1f1c3bd8cf10cda0f6c1ee8c6b00da0a5c6b8c5890b261922678c06118c6141420d4ce586da2dda66dc62120b5333e44086b49917134c8904c67808a336c8154c6380c202223e2cd37199e322c9858d5b0f8a33c40228c6318ce4abc15c82991b3640ac36f8cdb8f921dfc9614c63808a0aac63147c59ab6332434b83d907b60f746c1829905560a3c14892af0f8a00742c9861905de310a645cccf191633bc6bf804525c237fc6f6829919c9322e9808c8b19b635c46e6804525c237fc6de8299097640ac3e78823080d322e69792e11bfe0a646458cf11be20114672c4bb198747b48154c8b9bfe0a6497085cd07da0f641ed83dd1b06339434a84bb1bbe0a5c2c98595065e009409a82ef1916330c02182570c32454c2024ddf87da0f641ed83dd00ba007400f806d065e30ec2cd88cb05de206c66182571bbd37fe1ec83db07ba0a3c148801f264d360e0228d83205537260308193011136264118404999f333c6ad4d2b8026037a67bc0af01a5333e6678cc91a6e4c040228cf718ce373495782b90532366c13587c90efe1b8c9614cf79b1235040228cf7053222643bd881b080533de695804519ee310c1798c5699ef01141ed83dd00da0a5c2c98cf718af360c7dc47c59b1201141f68dfd04b21f143df88290fa2226414c826a91334c041ed83dd051e0a44957805d003a164c6298c5708aa116c44c4d89887e37246c44dfda6020f6c1ee85cb0b9a0a5c0368c529b931d241ec875307b60f7467b85930c5e0a5c00e82e69b1301141368d838f9e208c2014cf787b20f7417982e91a31333e66782ab19ed35e620d850b011134ae1ec83dd1a3b18b406482ee999f36cc67b804518c722cc998882498b733fc98083d907b60f7462d85890b4e162c2c685c70b7e170c14882970532017400e801f00da0bbc1978c630812333c6e98dfd1b1233dc6ff8d2b07de173412c80370c320bcc7dc87c70ef61f0c20d869d09d2437c6fb4ccf87b20f6c19783dd05de37246b88ccf1afe34746c183ef0b9a094c01b861905e63ee43e3877b0f86106c34a8d789b930f641ed832f044a1d3c12c869709fa437c6e49305257212dc6de53058dba0f641ee82ef0b9a4c242f88cc31bbe22226e4c6971b9233bc6f6803709d612dc096902b260a12526efc5cd07de1dec3e188990c36186422d84551bbd318e6358c6718a6318c61d8c43189618641f785cd0dba094c34b92090be14c6e30c87c2a61317342f888930fa24c7a95ccdc919b635c46e980370d2e1b7435a92b904d5316e67f83db07ba4ca41478c5b014e4c6a62dccff07b60f74994828f18b61d3c980822509fa4c2499ac6d724d34cb45e7926914454c263a79301044a13f43a0930905721bcc7de532998b633fc0369309a60210ea62dc74f19fe4c0411284fd26121d4c114821707b60f7486b8431057606c4307861108ee316c08f89a5265a4ca451151e18b5e0aa48f0532f8c36111a984ccff265e4c22999ca2b26574cac5b853318fa209aa997c21700f64c0411283db07ba10ec86b8611057606c4996c4e91f7a141c2858a26a6570dbc1bb8b9ca61301ec67f9301044a085c1ed874f07ba13f498490d7057606c4511861126562f4a984c07b26364c22993c595065d4c6e11282170356015c98d9140a6131d3c67f9301044a13f49938a2326124cac1cf8bd2a6571d3c67f9301044a13f4994c513179d4c9e3a0874f0de6365c5e9532582524c1c88f8ffa9833144c60c53078b56) (ReplayFast.packedGroup 6 0x30046288d090882342411385730e9a15c46068c1b184e254426e85092116291c6b78369034a2dec1a38d8c8883173c12a86dd098616ac1f8851f1b564d746d784410d223182628cdb50dba130c2d583f10ae615c42ba91131b461734628851f1b560fec845935d1b5e35bc220869104b231863e1913698a3089c2b9874d0ae2303460d8c2712a21374284908b1b5e291c2ca81a5014e0d9487245238a46148488e4c019abe36d4261874d0e7e1bac2b9857518a200cc6008d091817444c21c4c019b6a1b742d585cf054a017c2f88891111e1e3c440808910ce318426e4a7d8e9a1cfc37586f51abe300436e8d1714f930066af8c010b9e17346884c019abe13046f1874d0e7e1bac53e8c011b5e165460584110865302e2b9857523da3752600c5730ae213746fc851f1816141c6004d17807e16b42b885830b9e17346888d17099a13742028c0d182220842a093649a2f00fc9ae84b1224d34462b985751a2e444c6ea4a7d807e16b41f685730ae234446f184c1080a206c4138d7d1b8e0fec845935d1b1609643e18bdb088315cc2ba844117f22fdc2a1850914fa05949b14dc78ae213746fc851f181936be2b9857126bd35f62b985710b0a1a446ef935f1bf1344601f85ad0ae2133420288211102344426e8c0d1822150435c4d11899a16b4630c5730ae204dc25786910d691bd66af85730ae2376c6fd80b10b564e2c258932318c236bc37a8deb07f6422c6be86970dba449a37acddb01624e2c6af8dfb26461bd4630cd5f1bf616ac39f874d26f637ac37586dd27120fc42b985710aea4e3c2758dc7222610b46888c6104aa017c15285f1111222443bc878f091e4c74044538f8ae62f4a991c4b127120004002803f006636bc630937b085a37ac6e3869509d64c8a9c6c05722354e2e9ae8deb1bf6357c39f874d0dd612dc36e8bc8a71315cc2ba85cf0b9a34448898dc6a70f15c42a3854d17ad4d3e2d7803d04d949b63bf85ec8f071e0c2004c078ae215d483a486790ce15cc60385091821219e2b9851324d9218e03385d1083120262898bf6894f12a4253801f0b2a42623d4c837261114965f1855b14e9018e34b87b50b6e0fb443681290d6e1ad411881b7269e0c8c19085490a4a05d443188670fea20243d4927300c6474260cc5730ae2142c60c538580de42629c1c57103f2157a80bd0171041312e2c48c4aa70316dc877537f829e3ffc4108400a6fb170c8a4537b89b24d726f6c2f51bd94de62b985710aea114c228802526ef166c257537589b6157a22cc5710aea03243168458a6e715c4387856292bf041c22e895ea6c715d49b153718ae215d42298451002a162c8a0536f88f628a29b6c4690e5615e29b2c8810d614d8e51985071469471e8e38714a3c715cc2b89358a23f053c88f86b697eb15c4523854307962722524c36506ce0ca414485a4948b150451649c5938a2fd4522854f14912fd62a18549149d2f5607691e2936715cc2b88bcd0a822f524d1c5730aea4d944d18bf526c611f44d95167a2ce15e291cc85910393ed63b58fb501da195c91c536b83ea03829b4c573132e15cc2ba936908fa2eda9b4c573179d4d8e115821926c545f68be83e4a6cf1d9c24090a722cf459c33e49a3845615cc10c857508f612049b189a2a6cb08ac2b982190aea2fcc60e847f13624d8e0518118a2fb45f44095361896212d49ae8c84a6bf04dc2574c798ae615c4091812b0252321463c86a7095d4d762b98571026e12a29adcc8518f24d661fd908aa6af1c940fb856098fb0d141904c7398fa444c63953558ae215d49a9c62108a14d462db88a7115a1fb44118007080947263af86f923914d3e34d86fb06454d3612683a520b1272e12e825b059127164e289cb138d4d2e3b886f2a13b04a434b814f213a0c8a9a4d1ff0bdd4c4e2d693118dc60a8c2f84ff984223fe2975d31326214ae62d592ea90a342ec42892b884fb019c13e52db8cda4b6a9a3c5db25dd377e0588ddea68b0bdc44352fb8162185c97d533f8c464cfa9a1c3b521a54d0642887eea67f0ed4176533d8dba145299dc6230c994ce63118648a66f188422a53319442144c5e2532985d6164c14953278c5a115a8efc5a91b9a477c7dc531f8fa24052056c0ad041d4c362ae8565038214ea985c2ab263d4c260588617088d161e31a85869b1f17346c752ef86a60a52976c5cd0be14b8e85e90149173065445c51ed885201bc21e4fc9804a038a6dec52921d92d663e78823167f01149434b3d8b763f2216acc75199234dc16a8b3d09ce0f641eb92ee967b12c46b092d70b7601148f68dbd04d90b5669b8cc919ae31d497682d485af08d48f842d5a5c634bc64a8d67025216ec02283ed0f8a09541ec83dd0d2e47b4443902b167a09e413d8277167e0b5416b8784967b0f641ed83dd16b22cf41698afca60b1f441365301808e038a97ec5bb008a09b297ac5bb008a4bd243fd30d10fd4bb62648c94a5cf188432652e3a5ae346245ac8171169225e44088968fe30c8c3dfc7f10f7d44963b283e48167449435b406384aa02cc03180109b130c846c487eea587160c1904cd799ae0cd466452b9a5c6053a6d9c7790f59335e66b85bb0b7236ca904c6190c793f260228fc9205540a6012801701bd3f267e487c499af0cdc64a87c520520a6c69b804520561f3c41192e70992)))) (q (q (ReplayFast.packedGroup 6 0x17542eb8754a4db155c936434d8d7e0d32944c0bd01723f72936c499038214da8fac24523e948163a587450d522a928f8c61d0b7a1692039c0730459477e1438366a2f70ab4944446581d611f42325137848e03c4116512d87160e7c1484d15825234527dfc2c3210525563e2829d188d23a62ba80f50459239e47388e90b4925364a6850912a9307e7df8a4d1f7e141460f51278cc21692878c2370ed647c2702c76b1c09439e075847f0ca611a2850c0bd05d9426639e87450e4d42563b686eaa1171dcc9a650038ca64d9a7decc6d099632226fec23522f537ee1b8836f149937b622e8bbc9a5b378c22c8d2c9bd716ac36f90b925a9377e34b83209ba315cc2b88543179937262b98a709b5f13ac9604da7a3fe43421c6c38d035934a656e850715bd3456020900320552fbe17b91de95af2b5c56f847b15c126b65f78c0f08fa26b2688c1290d2e44b498348ab84a6221c85088aa98fb13242658db498e70ad48594c51806a3722253c5730ae2129a620c5af0992371a5facd3f0aea15cc8898d0094fb07cc8d64a47879603824a8c4bf0d69219e7ee8296892f17342e78a7d1a22125c4a88daf1b4e1ac4628449790ce17342e78d110dba1d342f4873f0dd629f424b8bf50d6232646288a47073a05ac0d28ae305563102523ca3909b6291a5fac8670b9a173c68886dd0e9a17a439f86eb14fa125c2e5814518e631f452384d51471291e2b88a47149a4e245fa8a4498fb089c10c81ab073a0e2421690e51a1531ce43385cd0b9e344436e8a7d0af6160c35a88ad2176125c694812b1ff636440a78c4118a200ec2e382bf20ee31ca433c74d0bd21cfc3758a7d092e17342e785cb10ce34546e88145032a31f42718c41085a342c15c806d25dd374624b833d1931369e36e857b0b06369a68ac5cd0b9e344436e8a7d0af6160c2b9857107f6422c63e86b1193231449bd8da712a131f62e685cf1a221b7453e857b0b061ad445387ed092e172c0ca8c411b5e25442168d0b1ae634540948c7c9b5f1b742bd858321293646020814e98ab07d42af4a7d8b9a173c68885cd0b9e12dc26184cb1a524e246848c98892f17342e78daf1a52125c25b8d10892f173c2e68daf1a5234142f48d910d6231441548c99082631cc2bd85830ae2371c4a88c0714fa344462a88a7115e21243e8902b000a125c28f938903ea4dd26e3c0451bf936be6c886b118a232642e785cd1a0a1b8c2bd858326f64d7468889510962369e02291269b23089c10c8145035a17342e78d05032e1d342f4873f0de61b8c2b9932d148134a62b985751a1e444c6e04c558af6160c6ff4c418ae615d462a9113188134162b985751b22444c6824c738ae615d46394d1585724392676c29f0556310265bc59b0b1a1932628c5730aea3142649c0bd05d5318622e8d42981b017c94c4b7b99664d6464e4b15911217b244bc8890fe31dec81b46b186823262247c16f01c11106096869d0fe1104e22093550826123c2208d5f0e8e1cfc3a68cbf0dd61b743588cb70e4e1c4c5f446b1997e1b7422c8c930c32095c60685a907f21ac4258889709aa32cc1f9869518c1225e25885730ae2329427183ed2186422c40d8b7b19391ac622c8c930b524dc4652803f1a52131c2024413891e104c22084591abe2c546628da719da345466c937b19d2439c67c85a90dba1a546f688970d61345668a8cf89b4f1164662861905ea02bc2d48ddf19b200fc80d870f1ba134a630c82f5015e00fc6d346b18e261ac268ac3ed099a37b480c90c2962b03346af8b150e9a1cfc37587510d0e08ac10c8575023a26946a54b15867e306a247ccbd082612361a08cf4882711046af8daf0826123c24693791be9123e2b985750b9e173468a448d891e16bc12985710aea123430a8450891f116469487c7269d12361f987c30d2a3802209cdc70c3202bc22084591b5e34a401e8d5f0b5e094c2b8857526f2114c2288d4f003a164c84c8d3f0b9a0fcc2b985710aea2c545878b13091e104c24687849bbf136c9b84dc78882116468d4d2985ee0bc46944dafa6aa11023ccca99152a14244e64441888232646e38ddf007a357c2d782531a86359417b90150c2e02c468487990962136c6d74ddf9bbe15c49ab4ddf9abe12c49be803d1a7635ac6848d4f0b5e1b7434a91269bb7171c8784dd788ba218a6e8c5710aba158c25881cf080a481406a4da78ae2209440f879b1b4d371e64c8341199936e6936881c9b5f0fc43e387cf104610146d58db512a21a543e147998ae21f3c3e587991b4f225406a863f1b47073c38785609afb4c6c3e34d159ba2444c68a4d178c460bb2684c4d726b931462e785cd1982444c66e4c27a40a100a5bdc2590f861a5c65f4441819a08641108441196e07ec5bd4c0d8ae615d42e785cd1922444c6554b7b997e357c39f874d0dd61b7462886f594f2150c5f044418dea11045bd8c2726f61cfc3a685710dd6342468b851f0966303268bcdf909862f22684c57318a23ef45f081650a8629e2628c57117b5309e37a844116f64dec6af86dd0ae237e428f8bd70ae615c42838bcc98371b743718d9e96f7357c6f18c010dba2dea600c73f0e9a1baa5bdcdd70aee2f8253ec5730aea173c2e68d0d222636e24a8c5730aea173c2e68d092226368a220c6f51abe1cfc3a686eb14fa369c6da84c30dba) (q (ReplayFast.packedGroup 6 0x4a0208bc213022d52de2c494b6a97b0acc166527da5a649f2a3fc21328fd52ee50b823114d552e65cd8b9908f62e4aa5bc58b0cd516862d993a08b3b168435484a3005d165e2cb859ca9571d4c3a287510e7a52aaa5ac62508a952ce3a98751296302ec05c822ca63b4c744ba52978ea61d44186830f252d40763a98751292e50bc80e54af8c4e0baaa56c0c5045952ae8718296a9173f44a45802ea953059c0b180e2a94f078c07140a181420e74a52d129044640d2a51ce0b023547de10891f6a9431a9c27153dd87f64f72a4fc3c305d1527602780e3293700940b95495843a0ef2a1fc51329294a8e109943e917722ec951549981de038aa4bc62705d103ee00e80fb238152562888ba2913f0c3444f549386620cd4167522984be09741309228a92347b4219548f8e7a1d2c97f547d814e51f20b4c24b2866028c894822301de47d40b481aaa91b059c071548b82ae06a2a44c25d04b60b1aa26c3892899521e25286a8a90b15548285483a0ee0394025811aa9030d941b18185052551fe111811ea87f088c08e5405893613ea46fc8df13ea501459a48dfa87e237c593547d873a5162a3dc163035d51e610d8ff48b3b1674335444184b21102a3bc41d09ed51d604394738f1e1fbaa38c61d0c8d51be05282cca8db09741308362a8d7189c64954698baa184a911c3b1036a488aa33c61d0c91519620e943aa24f199489354638c221baaa30c01b0052038aa2fc7530ea204c40b95457870e0a0ca2b545d8e8a1d2c24d86a8a8b7013c0b9545982d606ba0b4c16901c5515e1948362a5a70fec1fb84f698a7314c96949ed83120da480286a784c20fec35385a4921f0e5c82c48dfa87e50144f648dd91ba237c2d2490d921a243c2d25455871246baa29c32906c9514680283a8a89f0e84377544d865246baa24d43b093610bca2484faa8970e2c37754498426047aa23ca991526143c4e6544584be09749cf5443894a157aa20c31d0d5150fe288850d13e150f624d90c4a877126c27b54398b4a126c8025437820208b24b5c23712d550d60bf91f4a867028c08d541189fa504427b542f81820baa840c75904764204a1754318026007412380e2a85f0df445e542d8a262b4aa15c0a5087950a63018688a277467489d54278a2627a2a12c51312b9508e1da82e896872d1c23e8b42a8430c94809541f83120da2a00c0a3280150761cc9134a8374ec48e05419834a10f2a0bc50915d150561e4864aa82701bc2394b8186fa0dbc5c05411830612b2a07c283070e0b221a6c17506991df6043878b0ef92746561851313a150362de940b8b8610f29d9c39727514a5e9d9822c81074a5c0414c058a123012a04c061275635e2a03c1310315501628785131655500e20485c8a80303d489453ff883a19aa9fec387052d4fee09e822ca1034204407427d91121f4c13e53f983120d9a9fbc0452055315e0228c5684fb174413e53bf848a03829ced3bf2779403e11a88bc90c321844074cf788f62a623cbc03d19ee1e5c7dc47bd836e1ef49124449a73a27ca0f0d00f0891077e0ef81fd03c14fd654c89cd0a262a7283fd11320fe0c4a611cc2914a214246114aaf876a0d0a4bfcac106e22aba4bbc97f12ee4fce23d897ca7e30dfc50c53ef80ea0a529f6c9dd15820dbc55753eba14202f49f4c3c101c54ee605d93b8a7cf02fc06f53e593ba2bc42858ae6a7c72774570850f15d94f8602392a6a7bf2f1c31c8bcaa7bb127401753db97ca141c5e847e38fc622929e5d3cb14a230542878c28a7b3286c5d6850f17494f5e0e583bca7ab01e414953d3a10e02329dbc075276d4f4602980e2a79f18e456a43118e8a1d4439e874b0d1e0c429e6c05f27414ec607b93b0a4e71d9411d9272a7974f2c525850d146d4f2e2898511181d4ece10e93b306254f262e085c708794f1e39e874b0de54f160be9034a7871a3c11653c180da01ac1b440dd802603724f7c9f10a0e27ba9dfc5130a162cb29dec9f5166a142459753bb83e603829dcc1e701b54ede1aa8294a54f02ec0f380e2a4e749cc95383e4a76b0dc44f2441b8ef6106a6c4c697025236229d9c3b9018a47029d8c0bd06254ebe0fc84e6a75b416412480e0822f088c08b53aba1b2021a9d4c24f20b14e9e0fc80e0a74b1cf43a586eaa7470a0c1b353a180724e828a9d15320192c8623e8b20a743021c84388b2960f2c2c23d8b06a73f03cc189539d8a262ce29cdc0f32733091c08f5397817a037a6d9cdb302a14e5602380dea727010c26993918d2e43529c7c7ed06454e2e9a48402a713091c08b537b8252377a7e9c21d1fa511061f98440a40316b490052e3807a4b8a947c23f251d49563a29254a03716cc80d4dff8b5637fa5f7c03d17dd371e2d68dc69fcb0a847f24dc38b52370a9bad2711eed41069579040a3e3131c98d4c1f8baa47c251eca3d183d37c601e8df0a6cb01048155363807e1012898c5ad22614d161299344a627173c9894dcd8b5237328d8c241236141561ea9054a69f16ec9a742d985ea0b629aec77520b1477e0c291dea3ab08d48ea51d3846e474a861c3ed2185221e1298886a0930dd435f90489f7f012c7df535781ea43d29a7c04508054d36108821d02394c8e0299174a63b2b1c23e8ace85b302bc30c82d8a63716dc20252ef8a52115a96ad1c105cd487e369921ea533) (ReplayFast.packedGroup 6 0x1cf43a5843d2896184aaabd257052955561508e9eaaa7007c14a4ed38b6616b476955518b5e16d42dd8fa4aa9f03cc89d554d8bbe0a4aaa5cf7b09a63a4aaa4c67528cd457e712915f1c663884aa3c0452721551675688ab1dbd550e2db9026aa83173ca9fc29f2641548601c90d4a147428c2dc85bb1e8d4fee1d493fa9c371e4404248ab853a548233ac8ab0b7e10eca0683cb11563f24204858d0e8a014c95393230e7a1c9c2af853b21be1d2c2df90950b22163c04c8ddb0b160f0c850853d0792028420e8e1b225208bca8e951f29722df440a88752a7e19d49e586711c6154fe75d94e38ce24f2a33ac2ab15ae4f2c92e850d0cea538a455c8ab0b8210f2a9ec6970d6d22ae4558434a84f01147498e8b1d02185ca135525808a3dec7878619284f0bcc80d48aba81a1724302858b078642841e485a70b120284081874b28fe386c12588ab27aa4ffc51e908f067a549c1b388c4a11f423c7088e791d5a00e4a9c508fa11e38c471295251c3d423e847803703660a74a9c8e7c915750342e48e1b049608bca3f86050b160f0c850873d0e8a1c9c1e585890e960c04334907f20b613eca9794271c6238447198e291c3e22ac70654278b4e040ca1395379cf23ab475e8035099654e2a13c58b20b60f0c85085a7020600dca1384b12a6e101441287d104da54e4749953b85e63a02a9cc405104a1e440ca8085001a43baa9bcf451e7a3d1c78088ab1d0d509e2c583c32142547439e87450e4e14f41e583c9284d54d67a384cb1d0d423e01b902b0f9e1e3c411808d032a423aa97c04f09ae52fa847ce93214a423a8aad1551c5e54bc7085155aa6a455474f553585560a7477555339c5e0aa47085531832a3a3a7e4c0171f9154be155829f1c3154b634a86b6aa5720cc22355299c6238441798e1ea91b092ca4655279e6e3b747118eab29db0a74a76552585e64bd2779cf6905e63c1a750c2ab2061386ea3f91f70ea6047c47480f3296d25fe4bf8af09c2b3bcc7508e1b1c293a8615082a71d413bce7798ec3053a38e2a91c3a90662507a70dc29b1c3528061b88a00aa43017c818549f8c4e527aa76c05f29d9545e18694aeaa071cf43a586eea9db16d4818c037206240aa9e9c8b300724f4aa75c04309a643523e5c06100be3b8231fc7cf0f96208c44a934f0c7e0bcc7804267815e0bc4133542b8b6a40aa9d9c5b31f513be6030805f1df10286050942b2469028605093b2a9473acc17b8e66a767029439e874b28c60f2c39e942b0e8a1d2ca51872727661354a3f84fb24d14ecea8b94a32766182407994450cd21d2c08d94eb086a495c33394491701528e9d9860929461cf43a2942b0e4e157c9d986092a2e511433486630e8a046c8fb94eb086a495c82d853b0cce12945c053b3aa2e5114a1587450e9653b484c9493276654841389502aa4353b43a2874b2806540e33395030d514ecea1590990a7a1cf49d989bf2a2e19a4331811b087a376c02993eb2a3a509ea1394b8aa3f546c46f551d9ed23c1c75982f311bd22ae17988aaa7f74fec1a1551b9d723c2c1798f76aa333c041798eac9e073abc1798f02aa2f029439e874b28c60f2ca8b54e98c4e19aa4dfd4e9137d545e39e93b328561d14a8b8727078614f45a5855527b253a4a13cb7d102a21d492e876b284e538aa8bc74b28fe42dc93454bb86fa289a629cc5313cd2d2e5a594baaa2b41b45ea55138a862f0aa88c1b505ad543e12d826f005d2d761bb8b5ca76b314c9da89f4a9772e6450785131739509e286851314412d2e5be880d29d252ec5a58b89a84e2c6a5a5d50f0a262f6c5c491831695543e5128a0b230627daa5dc801287f2c5c5eb8b87234a2d1a9ecd3d9142750fc50949bf937e52eaa78ca7514de143c4e04dfb8032009c0714b7da9d253c43b28fca940737ec5be837d140554363a2874b0d51542e2de8648aa131da41f24c578b76315a509ca13142d541e1b8837d13fd518673686df1ce150aea30861d0cbe19242e185bd285553fe3b4867aa9fb1c9419e84e6a8c30f2ca7f86430d0218743a580a529fa51fc08d826f28c2038c524801d2956541619d82ccaa07135421e54ff879653faa80c92b0a262382a7fc61d0c9209c42de80a529fb0b2c167811b070e495ca554a138a1a284aa7dc03d264153e63dd81d8a9ef1da433b54f58ed219dca79d171231529261c3946d14911e5e1788796a91b06a4a59948ca9e353a491b918b185153bea5980e2a9db0fdc1fa8438a9d70fdc1fa8434a9d326fc11d8235138d539e0a084e2a7f74fec19754e5a45a158a5becdfb16f9165e0e28596a9c715e44ddc9bb17c9538624f8564a7ff17749ff54df814e10eaa6ec21b0446032c7e854db8aaa1c9aa6cc3292025535e23e8a1ea9ab019c13f48bb91764742a61c7652985534e1678355059527e61be89f8a9a33f440d854cf883a487aa66c48117354c3e9878088a8cb1d2ca329126a997139c24c8562a5d7063497554c9826e1372a63c3290d51531626c86a8a9871d645d753fb8ea61d4409c93faa98303d408e43f987ee0fe2910d22117d152fe09b81729847308ca6094bf14955306289850b183952fe2838a3e970317742144597970214ea1fcc3f90b2e40ce07a8472970314e42508564943300dc8194a05940a0dc450c4b6397022d8a4dfc243046e08f44df51dfa3be))) (q (ReplayFast.packedGroup 6 0x28c05083c904e7548c93441dfa96e1b5c19e870f2b2e52dc36b958d01422df41e4816901460f2c4df8331078617a42ef833d067642641b5807b0e1e428cacd81df0aaa52e4abb8fb107c220443ec82b1288637f417981132836527c7ce8efd0d2e3c3a0efd4b70dae56340508b7d0baa0f240b480a3079626fc1e185e90bbe0cf419d836b0e1e428c0ef94e3293e09cc31f94f1098e45e2a78d5251d7918fe851863f1d59538eacd80a300f65674a5c957707c220443ec82b11bfa3f0658b9085162537f67e082f71cc255fc72941df8e1e563419e80a116fa175419d90a3079205a405183cb137e0f0c21785e90bbe426429e836b00f61d2c27e822325460334a0d949f04e653c4a5c957707c2204440a87d90f760ac46fe81df0c7e13245c254b781422df41e483c302d2177c05194692ae652dc10982232b1d2df63a590950bbe05a405180a116fa512e1e483a8a8872c3c58b847b16312df60b480932ade0624aca45df8e7a05a404980a32b1a426419e833b01421d143a890411d460d4c1a2838b0bbe10c45be951f2a3a538c45b4b7d87ea0974a01944a916f3a4c7bb8f251a223dea2efc70f2b1a05a4051873d01421d143a8904106a60d141c594430676428c217921f2af20f2c2f480932a9a0c041c28ea304ea026c1b5807b0bbe04545be8f071cce22dc7594b7da97255dc5be95a1855e567e3ec8810aaf33c947a28f7b147a55e2a21d58d067602843a281690e7a1d44820835321320f2c2e480a102d2024caa6825d08660fdca2154ef853e360a7d8c62508a1177e2ef93b729de3ec2acec0f32835566e7498f452afe3deaaccc1a1045956361e4958c95cb2bbc572850b13b528be23d8bf10a2628baa25c4d52895565e7b58f3f2afe3a325fcc50b17f128de51b8c0eab2b2e042195593853e371aac6c16901461874050874b2b1a0ea4a859094ab1b05a4051958d01421d2c1c5952302d256460519268ab1f506c08e558d8e4a56322acd0ed0ab252faac6c0a10e8a05a439e875120820e2c1a9836b067a02843a281690e7a1d4482083450146024caa6866904ea01ecac65589ab123dc2ac6c3cb0c62519c2e184e72a92139c1e589bf2aee52e41f088110fb20abcac484cf279615dcac5c5eb182156267ba8f211a223a3aac3c04928bd561614f8eaeab0701b4aa65581843614da856c7f11035360e2dd8d8299ef33dc54d4fb1a15a553277dc5b707fd3b467d88ed1053e3beaabfc5b70086134ca13557d807e4e42abdce6d053e3962abcc69726a21adaabbd55b15a1133e2678e95099a3a1a267c4d1099e3d1aabaceb31ece0a7c7725573aade0ea2ab8c37b149955be3a5917186620da2555c371155545a62ef8290980b45c4a844a37980a28dc51fc501147d30162878c048cf71d9c8b4867aaadb13546ed5417a82e277c28389d8a82f144ca0b556b8a0a2b924e8ce0513a155a67118f35054a3b72ab3c06120612a9e4e98ab906de2a9aab2ca8d153a0dc4544556395a62ae41b88aa69def2a344e6837d15393a8e186949e9c3b38747638ea31c2d387677b8ea30536387277bce3f053a3bda751c2a705423a8aab0cfc505e63f1aaafcf772abb38c41558ebaa5c704a49714cf799ee2a42aadcacf08f62b1aaacc117035545c68b894f6a9ff53fc8c55557957e2ab41b88aeeaa9319449e593d916fa53fe8b894fea65f02d49975545853a021aa93c5b91155523625c84c51f5d3a7626584c3096e3a7288bd117266d05a60b4811aa84f45dc201515f8b86519a3c2c0670f09423e5e38bc508f62ed2817c5b71da939fe565850913a519d64e98ad306fa2ae20b4c6751cfe47dca3f908f205e0fd4344860b014250a483b83c902061d1439e83cb0e4e382c6fd816909aa2a9490283290662457a817c65f014240ba847c6751cfe1a2430580a1285241dca3f83c902061d2ca13908f2a4e0d9c46291db291954e61bd837515f554de1538e18a11f509c33a8e7f014250a483b865f28d6040c84754c7849606aa847c70f067a423aa13c0a10cea51fc8fb865f205f531caa64f9d8c7e5494a1384d30d6e2204410934e8c7f3c047438f451e8e3e74179863f110d39fe33a865f0cb60284081874b227e1a041e491f728fe531ca9b954d07ea47f473f948f02d240baa9bc681087940be81783a9118a3cd42d78eaaa98f1d4c3a8913724ad40be1d488c51c463b744558eaa9cff0da4130832922312d2e09584bd21dd22e697e91bf269d1e0601b8085205e09b233ace7f0796014c1fa95490cea028483b870f02061d1439e874b0e4e382c92b8dfb01c6452425884d5015602f4a258b4b0dae4254377842b06620e8427b87811c2239e47578eb5032a13ac511478184a622e47198e271c32383471085b90d720fbc033804102521e0245cc8b9115653b4773c5b91ef522e67778eed1cfa3b6477382f311712d2e33a8e7f07ea0f2c39e87452a921c9c92b8dfb1c1613540298fc90132155407183c90786531c8948b4aa98f02849d8944b8e8a1d2c2ef82952a9a531c333515f918a549a73fc67528961cf405090770e9610f42ea86130dae1bbc198833d0206428ca9b8e7f22bd54dea9b8e109cff428caa2803711563bbc73e8e7f2a71423e851908f2a6a132426395251cf1510e3a2874b0cd2199c5c086a928ba510aa25c5df01420f2caab85df0142) (q (ReplayFast.packedGroup 6 0x1c4c2a955a9a2ba1242249c56d0ad2065425c85170926569e4248856905b217441655a5817202fc7f644438ade15ac30b8442a5e715bc2b692f2892715ac2b6812b09254b6e09b802e90d315ac2b48bd6909b15bc2b585691096213441f886909064b6c2a955a38ade15a49a79525090955262b785692a91567634e8320a2cf194c2a6847b22cd566e2a791b0ab2f1d9c2bc4d1da92e34747f6559587b61b243aa532781924c9a300c6010bee1692ac7c6c70dd9563600c802701bd39467288296ab171b3c27e557987f6127488852278776489a95ec5b925794f0e9e18ff6aae7007407b82951fed55be351869f0ea913fe36587550d4613faab1d3371fde558607b8fdcaa934d3ca928482aa6b176c14a552f846208cc4ae55259082207a9a0c697025a377c9a084949edf03b47b755238cae09dc46341db83b61ee440783e0aa3f34d4699900aaa3b1b1436185a4aa1b1dcc1cd9150a8af08fca2b54f1847e03ac3b4865308fe1e9aa77c3952341538e36386eaa9871b1ca5bc41d216e088c23b549f8c164d2aa2fc23f0102515e8c4810ea8a71dcc9d4544d8bf6181483150578eda1c9a82ac41d24a11f962f5876101d2415c3f29054a33319743b78247233150f636384fc811b1dd432e80f51f9e1a2c9738fec81170234000808aa8773dd42608f4683bf077c2eac5d505520a8c74f41bd8bc21d520b0c7db03f505560b0815507ba444411681bd23895016352802f222201b418c540384ba0c6a9fdc23f29fd3f2e11f8fcaa5b315bc1ea865725b20c229fcc17d035146568ca8110899f133c7a08f7509a63a3a449c5891125077e79a81df1d554fae30f8646a7ab17e43019062a48f1ce43a186eaa3171d1439c868a83fb0b4c3b4865503fa0c1c0ff8205248d07f63f3906d100620341d981fd2315054e306814d8ee21a32002c153000a05329dec5bd0b26187c84b8612a2cf1d9c11b9166921b0fdc48653b3861a560a5d9c7670eba2eca9cec4d325e94a9673691f185e23c2a7f2c0351fc9460e12191829da716ec76951bf83ea54ba8bcc63127653f1e3b194c29f8b1b2ca024f9d8d9a514a751c6cd28ad0d361bb834c9caf1b2ca1d4dfd807247c26f8c5b51be12e76366944c96fb1b2ca1e4ad78da64fe24f6c5e527a9148e2b5852290a304ac42848efaac627b44778b9c93db0db41bd8b7091df0dd45ad45d59dd60a6c75c41df853e3b720b4c37b147102863a581df02d2540c05083c901462b5c462946d13da23bc859843107ea175404992a306ce514caa68ea30cce2374a0188de95af27b4477816903be540c21684310baa028c3a58ad693df4ef49ce89ee95af4a8c3448f2f1e6e3cd427e8671184527b647780a1216605a40ef9503085a10c42ea809b01460f2408981150d1219d43a2873d0e963cbc79b8f350ce24f2c611943b243e13dc4f6872691df077c1e481690146540c47780a10ce924362ee85a491df17540b481df01360284477890b0e1e420c4864a2f945e2f924f6c3c307964fec26b945e92173cdc7948e5f1d5616cc4f691bf202923be0b481df2a06175404d80a301423cdc79487450ea21cf493488ef1d560cd484190132082242a477d34f104a1f4497e82f31dfe189c9f546758cea2b5c4778b9c95af0dec1bf8a0e93db100c9a7803f1cad274680c83fe92171c3c79b8f291e7216cc485833506823c5c7428697201a134c80b490d9e723cd47948e5f0b561b74263803f284d175605081690baa197cac186430d02197432d81df2a0623ac30e809301460f2448688c51e723cd47558edd0dba0a7c56945d583be540c2ea490b9e6a3aac76e94ef1e511756050890b0baa452a486c74b28da27b41b18b81065210cc1fa85a4921705a4392890b014223ac31894670b8624344e84a2f97be144c51449d182d2028c0ef83c901421d2c4e888c525460d9a4e8cf391e523cd47558f331dba130cac9490d83be0f240b480a30796024c05087450ea21cf43a590412a9a19a4486833725460d92486c9bf0ca2139c9e5863f27b2552451794f52b162b5a37ac6f517b5242e0b481150226028404d80a307921d14a33858d0b8610cc48583cb22ea038c7e494b301761c94486494d8dc21b8c7bc490d89ba14e427984ae9217519c2c688eb0ea61d441e183cb254e561c11693fb031249a2477c379145523ae02590dc91cf239c4a688ee91cf239c475850b1291239e289850711cd077e48581df0cbe05a405180a12b060f243a586890c1609ca485c16903be028c050865f2b060f2432d86590e961a043219095075227b493448dd9f8a55847e382f11cdd11ae14f8eec87f3466c77641df8e9605a40ef866907f210c484a842d20660284ac1809b01460f2c1e49175254655ca1fcc0a102d2077c334958307f21994330809b0146563419e833b21321c3c328874b293e11ac21783cb20660f0c1e4833122ea4a8cab9956f216e1b5c302959b2b2e55842ef950d0a5223745308b0b15fe2cb45818b33166246341e786c10ada19cc37e92a491bb2c4c28489e88c7f54d426384c91d29177e2d288dd121a1424485446b83be19a4ac6949f014205a4ac180a3213214f419e833b06d61c3c3a583c9066210cc84a841d08d60ea41a288b71846177caba89d115c9177e851863f29e23edc33886971f3a3ae20efc74b02d2077c21890950bbe) (ReplayFast.packedGroup 6 0x3662399cd6900fa21a44168733016e216c435842b0e1311c4239874b044642dc384486b899632e242dc4b110991cce258914100ae130c3998529099612dc658484d80ae45020e2c1c5005d210e26384c3096e36b42948da890830e840d748358eda513a416c5690ade2eea402d12708e211dc22582232b1616923fbc21d08da14ea3dcc4f909ee088c3a584768f4347bc1f247358796157a384c56d0ad22f3a382c47108e61d1490546338a6614d43a292128ba74bec80a4553839621c2241c7050e121692221c65d1fd90c1e07a84768503031c22b4269803200ac0b9420d802a526a105c5d70d961692067c76f0d1502de6b485d3016e19c42d585e900fa033c221820b04d20a041068da11b6e1354207804d087509a6338856f0ad2120c421886b098609a2140c5ab041a3712105c0cf1ad202dc3198281060e082a140c4c30501033e6b485d3016e19c42b7856d0ad2033c319855304161b7426184830fee1452319c56d0ad236a436e84b70f4214522a9c0cf060f01f46b48307099612dc8a48cb0860f35a436e85d30ce216ac183885d10b2223c45485ed0b061ad2105cde9096e18ca067cd690ba602dc33885ab0ade15a436e84430906210c422885d11220c1c2f685f50986173c14c80cf085a42cc1058c5f0aa633aa105cd690b56174c338856f0ad2120c36e8845112217b42fa8299016e110c421885d0b9e033c8598307096201f4705873519be082c63f47358ad615b429487351799033e18384cb098612c46d28dad1946341c0678529026e3f3419e94d909511e7e07e802e8ba7174c6b1879f00fa35a40269141085a12c43dc882d100a1354140c2810ef6212497984911b7d20164028dc4905b15ac2b4853d09c22f5c2b6856909322f3a3dcc07d009a4504258842d1ad2452426c863310d21ee442684911b7e2016979882d060d1fde420885a8f73187c31085328c6718cc6f447a1ab4e12423cfc7310f0f15b42b48bcf0e6b15bc2b4841d17751cce2658cb48e6317a421d472d908220aa2e9c5d31a7118ce248884b10b20c1a2e9cd69016f16ac05b45538ce215bc2b48483108e1f4498544438ade15a42218483040f20fc41a407d80fa16fc2e18689040d12163b894e2840f081c6b486dd00fa121433885bf0ade15b45e88bbd17ca4e94a6144858b86358a222c85d111d0c7e00f8172860f15b42b4933c850315b42b48857267908362e692f30dba1dec58a420b8ade15a43388483263e211a103c07d0b7e3572097c41d26ad033e2b685690dba145425884cb096e328c6de8da880fb34e46b4807d0b4e02de2b68569098e1b741ff92390a2901f66b4858d0b16033c6ae85bd0b82154c40d88250502209c3e8807d18d230f422180452b52316462e852925e20d3461a9345186d01f640e883f1036209c2c585a70ade15a401c915d1ac6110c2428483020e01f46378ce725e2337a03ec0b700fa360a05bc82110ba15b42b480b709a6360c0408516816f15b440d877b0ade105c08188270886169c01c915d104a1e442c687870f424a6c0448299053a02dc34b84450f3e0c1c39680bf017a348205bc8050ada1dec2b784170fa2094c3f683ed0b4e1cd43998731040e082c05b92fd05e618cc1d987c3063e174c3fb834e816f15b43bd856f082e1f4441384430b4e45741f692fd04a61cd43998207041608341798633016e1f0c3bc812f10f11e1e08187870f4302046c147878ada1dec2b7841704a6209c22185a7007245743e8879107da163439a8733040e082c94d808905320a7443d92fd0c661f0c34b8787002202ac3cf872d060f320c1838c7e8f3f32a464f8c9b20fa323a396c1f52359111641287d10889163e2698004863f1a5c18f45538b4e22cc6348c3d008a4292140c4c7104221ac6b182691aa9033e6b480cf1ab907760378432819f033c2c685a70ade15b4140805d00de131c1ff881b10421dec413884910d6105c221849104d236fc6db8dc5060e07721a6c4d721d90a062d382811036131c1ff4281aa4a169c0ee80490502063426383ff104221742b685690a2d0c1e26b8dbc8503182405441dd8b82077466542698ad615a4ad541dd819e568caa48045269e20943e8882110d622043da87d300f6169c39a856b040e0804106856904d204243d0879d0f3e1f643fa906d0f721114183858f0c72360c64b84d32afe154c35b81dd0b061a5c0a88005069a00341bf8281055d163e9a788250fa2221c64b444585e64bf2134d345192d033ea92807b0b4e1cd42b7856b040208343968cf3008a4574ad1934f2a92206c41288270f6a1f443bd8d250b7a37cc6c082691976221c33b88a30f4a042455880cf05e221b42228d271b0a4d0c6f04269986216442c7856f0ad6159c0248137005e02ac2228de1017e031c06480c3190e349c0cf8269053202a26c0c56f0ada017403784171b9d3496679934f10361dec41287d10f6a209c03d856f0ada349465c8d8100ba01bc20b8dca9b0301249a7882110ba15b42b484c70a2e063405482991b05349639a856f0ad60804106872d110e19dc45187a502122ac417880cf10da34942228d81076a434c6ee515d89764572a92c4c70206169ca92515d880a4574248c56b0ada1a542484cf39aba16f42e08cf2aa4b15bc2b484852a4a0ffaad6c0bf005d56a62b5856d09761a54ad48406ab57))))) (q (q (q (ReplayFast.packedGroup 6 0xa6ad3849480471da433e401b87ea24c496983f7005a008c014801b11ca24dc289893a87eb231c1fa802d004600a400d89370a122392463c9370a0224ba1fdc081118d0fd61fa83fb2a6d3b2614e8e209cef3b2478a82f11ced490e1538de88763490c1d853f78b764fdaacecff10d6955463648362aa931f4ca6a483388ba484c4199308aa6f05ac271552b8142461a5e6c6c9179954963a187390ddd53562e894d4a9df07dc27154e587820bb2a6cc7610f4f03ac23f86530bd61e9aa5bc357052952b619d88dca9370bb47ee52d38d8e4b4a1fbc3f707f651060bf84f8a8731974238400981fe0022402c5b7100944361c786c906ca084c1f545f78b1216542fb910c890b182c2425437872a45faa16cfcd243115462a88a74a83f0dfc1bd8a1ca82f0e2ca105411a9ca1592a03c7752839500e1928368a7e31dbc62553b5833e07ea9b7d1b50ac54db630e861f0ea94d8e2838acaa68752c4a1b533d8cbe40ba98fd21722254c4633385a50c463f7297ec62119cd4ade28692b6a5f70c941e652f98376091c116811d01ae3f52979c6c925211bce3b686f2a5b718743119186a597276c577851115bd4ade4eb851315c52cce3ae854f11752c8623a8c34931326245908b32a5374864a5a929aa5432e2458b4aed95b611f4576529b9fde0c5260ec50f18393b4e2648de89b7f060c6df444f81f2113a766d5511da63b342d48ecaa51b055c0d64ca38ee6328a224c4491665055612281550359499e10a81aca4c312742714ae5a82e2b92574c50d0a022ba2922cacf285a274a91ecf83096e3e2291cc3ff0b9e4d22911c5e10d8e10a2909c03f0805482e2948562a3df1dc48f2d48f0d1946f62b285630a52138a8cad2670ac945962cb85629be7188c6f94c8b8b6e322a8aec3f7084650e2891c327202543b607a80ef08a942f634b8322a16f4a2406f502f8ede1a3280ad28901c53ece39d874b0d19214625c88509be7345c17480c10631113e2278fec9bdf4a24a024de98b76329a6f0d0b5000937763ba913c9ba711f4aba4b818cba2e026e7cf6b098e3cfa6e5c0f30631371607a84429b7f1b1c27d4dbd846e150c2bc4db78c4642826d6c7710c1644f26d4c47d01d64db26d2c17d27dd212e34b884a9b4344bc0024d998da6507a6c2c41d060d36067bd8e7105ea3c3a6b4c70b0779358e2e793109abb017c6ae4c35986a444a6aec2a125f1355618082d89a734c9c8b084529a4f0a54429d0d700e23f72008c3f300c213ac00888530929349629484ac9a431b24a774d1d847e03448ca47bd8a921ef2689c2e701f23472683c57323c933ce350832e99e316343224ceb88fe53fa673c4e725de138a66fc69502564b2a0ffcb6314a1044602492da8217042c0ff8110898b13142618e949997289c65dd36f143d32e610b8225035532d611f80eb22ca439a401d18d036a49123f4c24f25091f8e3ba93a885f70bec3f18676840709dc1014209a2d2435c34642038df60b4c101820504120ecc946834e8fcf0b9c06094ac84070b4c37d83050fd21f9c3fa880304060d3a463c27701d2195446391bd021d32c614d829d1c4532a6a9b8edc99470e3c36486f28ba716d42e948e591ca238c0174c9f825a567264dc74b2b060d9a303c62108ad17f62fe86070b49325ea03822c98a7167c2c8864c90f321e46294c8f84be23744844c878b6616b42db8fb2990716b48174c7fa28210b42c6941098df16f462e864498d30dec9f84bb194a20de45d845d3807a0bdc2e94c65947a317e5108bc10a162f2262ec5930b16184a62cc45d105130f62cc85910c252c165828b1b06fa27a261bc25f280530d68028fcc9863487c4f68ad6979b18343b883930de52c56364836495630c9c1b04949814e06ba43dc5b51ba637c22f7c5cf0bdd21e61ef93b490e308ec11f896290d70db413b8edc90d329bc5e5854f1789212e2e78347054617c444487d30fda09fc006832090870154841482d84ae02bc3bc478584aa1e12414d52b269d201625d9363224654b23fbc0bd0f3f013c67847878d8e13da399caa50d191c26127923c838b07240e24705808e56b2319c6c70ee61bca2b6c17f048a06aa225c4830b4a112c29c4553842a4d72298d2a1008204a485e449f8d8e42da249c433256e10ea248c73d0e7652da100c42b08e501f62b68569105a124c03e41db867a18fa05bc37903b501f64168d6910d202dc03e88430e1101f605b882d10d201f42b685690922127c1fb841d0842107c4a48c030906137427187f70a7a15542ab814518422a14100844d02e24982100c56d0ad2252410085531fda2e3c3a591272882488a24fc491105a15a42b68632892302dc416886900fa159c2b6856907f61e1c21a84911292300c250849f224e11c423b844d0a6214a410a822923f6139a249c41d179d02de416886900fa15b42b483f50e6602dc249841d0842252460184a1093e102c0179127089a03e47f6449387ea15b42b484911292300c250849f08161354893870508ee11343cf4491894a12644a38804816f15b42b4882d00fa02dc43487331ad21244249842b0c671ee45e7449387ea15b42b4843b18ca37bc249841d0842107c65c89491806120c26d80570c6614dc22681c4892315bc2b68569085a10c49288dcb1bde1244425882910b2105481b85150b96344c370919d0572) (ReplayFast.packedGroup 6 0x19348cc864880030004006814e8be71eac20c45dd8176529a26bc4d721c115ee31585a4837b17d42bd85f282ab17740de401b803605528b7c01b2621454e00d92f88bef006c2fb512780364872088c01b022117f600d85fc8e0b006c382444b8036112a241c01b0905082e00d820a838b006c0e2473380361cca88ec01b280941ce00d90728377006c0dd511980365132888c01b2a39426e00d91b8a127006c9ea46018036180283fc01b29a1177e00d85dea0c7006ca6e4a4980362922823c01b2a1d407600d9464a023006c8ef4fd58036522a7e9c01b224d3f4600d9204983f006c60f408f8036023a04cc01b01313e7e00d92809bdf006c8e24159803605626a4c01b208d199e00d86669a73006c92a4cb5803647ea647c01b202130de00d9118954b006c55248bf803622fa5d9c01b21352ac600d90629397006c7ea495580363f424a9c01b1fa5193e00d864e805f006c01745a5803616924a2cfef1a723ec4ab046a38036026c6f7811c8a571a8c29584ae905f1fbc12d825d03be3af426589448fdf1fbc4174945867a39e2417c25b04ba077c417833d128920be12d825d03be0cf473e47ef84b609748aa81cb04c2254c13b89cb00820a7c4aa8f231ef24dec2dc87ef105e208c81b84051ea210b47a149cb84c2096c75c8ea91a223af24aac041053e3c8c7bc869720764dec2dc850b2b39254e0e5826104b6097412f8e9f1dd63b6c76c8eef00821a5c09493070dba24fc45382d3271d253e12e825f12973c2c14f8ed891cf168c2c8859f0b32239a463c2d3118d251673c829f1d21250e020893f8d2e4af249ec77122a524ae130825d07165542494c3ed242600fc8b749278752231449749238c162486363934a923f1d1434648d78b1a235a48ec4c31f3d008e32a8022906716cc419491988fe32d248bc25b191d1c0e38194da92274a5c468491192aa3322487c775205921c6121887091ff060455848f78d864252476c76b1765238605e9226889f1984227407d80fa35222b5c01b0602072c88840638ad6018a46cc6cb2891235e2ca94a08ab3135c2ac4267807a099a468c6272039233e265948c919b0dbc93947a7a2c241fa352cca91d3e3aac1508e108adf3bcc759452389923682233c0f51fd90ebe91b906f06110eb6130825d1b32168c2c8859f0b3227f4aa888e6869705fca1e41cb92220eb40e594452b5615bc23e892311b1072e1d687a71222072c12e825f288a1a948498313119a194439e88d9042a243c12d825f11a2090c4678f071d660bcca7f41cb8396040c3d3891104ba097c849834b11ee096c2c880270b3e097c00c83c70792036c479864711b90d2e48883ad03960d2c1d7825d04b60b1c4e580a711c2144c308892a875f0e741cf950086971a9412f825d0626085492d41cb875a09042b487a7122230dc12e825f0ed6072c2339237075e1a94189874b0ca2039c914834b1225119e2b78923120203ac120825b04ba097c35283130e9619443a2821d044648a448c846706d60dbc16380a711d9119e3b583cf228e381440a853d107611a42338411087e13f429c894b129e1b040bb8522839724441d681cb04c2097412f86a521260c4c3a29495124115be61b825d04be424c4a141cb8ed6090461b904b246e0ebc48e81cb127a15041e18944875f204c442881510761e9432990ab21ce19f403d84110e610eb64888c37127e1e9c47f892312a6194c2b7826104ba097ca2286a50626235cad5874b0e7a1d14073821d042a48a41de8917123e0d2c487892686970f4c130825d04be1da411f8f1f1e0e3b941d683af06920d2c88e492384ba097c84947a79222097412f90930f4d23563af8fca8f4f244461b944512461e9cad588d908fa250a3d3c91104be097418982150532096caba8c3d250a248c48886a50e9648a412f825d0626039ca22825b0f4e236449489190ed60db482e807b28ad1e9e491876704b60974aba85e91222097c18980e7288a0a6400c905d1d663b9403d913305363cbc46a94570f4d248e4889445053230dc12d825d04be006449f895311ae56ac82e8eb31dca55d403d9133053e30f484594f1124d1e9e4888c3711a2248c493876704820e843d3892aab5b03aca2b48d5922230dc46b88d51e2a2342ad5c911186e56b4ad588d6ab5b244461b848108fe24faad5c47b11a956a625784e08cf7090c23d867aab4f11ec82543f7847e0fdaa2fc37928bd30de07f8669186d36ce0948db2a2a7182c85f41cb8396454a63fc76528ad26ee0268c7e8e531daca2b471b8ebe0f8a38cc71b0e521c624bec9bb17c125ee4c0897b0a0e25f2ad1c5db057a43929a8c69726a21ad2a9bc0430b6e42e2880c01b0e86513484a4f15848611ec3298f149a53440469452ff8b9e16bc14f85f0990716ec6414e8f898a3a3a969c481130948f636285e68f0b17443c24f9f898e12dc7cf4fa1898613042598fa0a2fb08dc11a82331321454e130825f0e1a0ef28a8c01b044603e407e81b1022206b27cbc491217d3c563b4917c8c8b16f43224f0d8ee24bfa675c611059932c61698e5a995332c465447fb8ff61f2249dc6c906cd1ab635686ab22a524de050868a90ff15bc43f49319dfe3aac1798f36925f3bfc75582f11cbd23963ba9150918f18e4786487f8cae21fa1fbc65319d50fd662b8f28805b48f426384b51f2d)) (q (ReplayFast.packedGroup 6 0x2fd43d7878b18a147ae19d86b11892064c01a8d5f053216ac86d91eb17e94af644588a89bff1a5c1a3937b1fe237fa110c33b04414ac619d8227043206c2954c33b044e1cfc2b982190e9a1bbc0d88c64a50734ec86a8d6aa4e7478c68f522982ee4dcc6ab51a5814e3192893c0a5014e42be2ba8ccb2466142c9b450ad806e017c14e808892c70aec9a3496192c625842838966a10b05dc97b8d5695d32ba45774ccfa01a206c3f681290d2e4dec2db900d270220841bb8cce98b733a462d8c8c9ba315cc2ba8d869b93010c9bf4da1832e43ba6c3c5d90851213e2758c81109e4b026bbd3591b8133b6944802e99cb164c8ce4c918086368261ccc91053a30e23c1c0430f053206275903698e3330467a8cdd19b231c467490c309d642b261fc03d25792f762dc953c972f1a5434b8b9719d12f6e30b861919c211646624bc38ae615c46ba93591bb12ee62b985711b0e4d646fa4b97a3c6334242acad51a61202e01284ae8e370a7c66646bd86f633922a2c195032e313a29fd0af17d9149e13a8ced054a30fa28fcd751aee11746b944a79bf2129c6ea44ef808254fa231c6ef18c911862838c1683ab35ec2758d7282ef14f43a382270e7e08643a6857103aa147c58b8bd71772122c8f1854502ee0f0c1e583c913662e1c53a8b990e4e11841b58bc306ca2f845b692b106de289a230c7470e7e1d342308be108c6547c376446387422f6a230c2350ae22f5c37e83d10aea2eec2b98bcf0ace1af43b29125102a2034405880110fa149c8d283b308be118c5a382d123be46044cc41778a3e15145dc91e3091615c45eb8575177615cc5e781d5044e08642b3940517c605bc1e383c10df22e645c3875f037214fc51392b117c21af45e18b9707122db438d817710222054406885510164aa427784610a4d2f0e113874d06d60dc41b28b6c8a8b48a41e5854497732ee428f81d5079648a45e1816b17b714fc5134bc3977214f41e592f8977314f4a02854502de138256ad3591a9d26ce0db81b914ea0f145c3453f831a15cc3a68f0d24d1147e28f81d50a7e0f2c2b889b315a914fe29f8573266914fe2b8851f0a7e147c29e816503aa1d44113873f23ea49cc2734ad5a5062fa2566cad50a822b325cbc227043206b229fc3cb0a7d147e28f81d51b9232044d9c74d1e19147e0ea874d0ae2150c6e885071e1a2f6a0eac1d50a3e073c914816b0a3e073ca028bb903aa051429e87470e7e15c45cb8bd717be289c0db865304622f0c5cc918d102a1eec0ec87271366104a5e1c51f039e0f24a024b978a3e073c2b891270a864f5228fc1d50a3e2e5c0b785458ae214fc5eb8be30a8a2f125cbc3cb0a3d29168428a230a1e2f024d9c5e90c6253d229fc9b30a9614fc5ee49b3979615045e14521948a289228fc1d52452147c0b589c08a3f29d42848dc884431cfc10c905883ab14f410c82210ae226cc0fd8bb90a3e4b2c89381d514ee148428489c08a431d1ca02873f0a7a2ee432987270c62449c3a68b9729fe29a42908c818a0e29e25cbd40504860f245344521874a4a420eac53d044208644d981fb177215c428f854317b2194c64c81d5259650143a3873f0e4e18c4a7f83c9172d147e29e8221043226cc0fd940519322ee43a8822b0ae615c42ba8b1717ae2f7c53a865303aa075c9c7863126a64aac640851f0a423214257802507920f0c5cc8d17170e07f4a7f8b4708ba0c6c13a8bf4a71f14f41108219136607ec9c794058ae24fce9888be317ae152453a5311a7e629ec2a08a7293674c4429e938f136604846b249b38a7a4c449c789b30e7e1d342838509280a15045f4944f1459501639f874d0ae22f6ca278a24a7e7150c2a78bdca7ab1424512538f8e8e1cfc39353118c960f2c9885387848653fa988d2ab0a7a15cc2b88fc9095e4be62709228a59711ec53b854317b148a62b89229256f4adc2a69512a56f29cc29f8a6ea557166c2c68648977315c42ba8bb91776150c5365297844e08642ba8145032a06ac66552818b861922939c4310d19496e00993149adf1a5434b8dab23c635ba92ac14509c148a653a93871789449e6e88dc89d47503c1418ea304de09c447f8667224d47e600a801d018a02a40d39598a15f11f423f8c0e9963011c8fc4bf9a27650c41494a3382d62102518d2cb256e2b8c28789de92370dac3f188c4921327b490f48d391a6182c404c809146a141c51848098a122022469cbf31466182c5fc486181f203f40ac4795858242ca25ec12b097a1252059c5bb008a12ec059471189b24e3236cc65529e915560a283428033234c2aa83cb003223c231bc39f0c1a1bc200cc9090aaa0f0c48d80d10aaa0f2c013801901b6072c12f8cb08067204c442875b0caa1204acd92ab006619f22b4c7751ff91556629958d122d0c26381873b0aa9043e2a48860821b126427c40338c6e18e432a824101d21d9c2b483d5102a203443a87a520da15e4087810d215e0c243888033054a02bc2e7887d0db21e5290ec95503554816250815d09bd01ce03b8072a3f718142fd85a4a3bf03448d551c5837607ea8dcc0c90c5a0baa8ccc0fd005d45fe1c4917ea2730ef4116830b2271155624c922d0aaa51e2807d199252121860db915b10c2403a8ccd095212e307c84c5157890209048ab47ab88fe4fca2fac0bf00a6037c99185c30c42) (q (ReplayFast.packedGroup 6 0x4ae25bdcd4b0432010c6af920f10361dec24b8463053e2fd422e8419001620a42c282190086357c907882111024ae46b5446388c6206410c446388c635aa56ccfbf03a9118e0ea8c011f7e118a25ccd0d08b233ea231cc0115b220743bf8b7b00c608642db881b07da07545cb8c0d19ea2f6c23182bd1982095425c446384322b645cb94eb0dae16dc4108881104a1ed42b98ad519d22b948f1818d08c5303656c877b1a9607542b8857526a6338422e8dd719820af45634c0195b220743bf8b7b00c608646a58d5f092e43446e686df199a35940ea804b1a6a0afc86e4b7b843216dc0ea938500de37442e58fdb1abd018e617821909a616dc4108881104a1ed440d87ed00862b546e091e31ae61a5c6458063183253aa56ccd83043112ee10c84bb0b5a44c441288210f6a220456ac21909a6010c0a283fd02ee355c2b8848b201254b42718da2947b00fc86a495f8a1653aa3d4c41107fa10ca39ad59304311c6e03682bd232d08660ea81771aae1cfc2b9874d1a7610b40268735223610c426a8d5f0dd608646f3895f1b7508663d4822b04321c6c08e47a98e7e1d3469d81d508621bac6af857526d21ea44d1c6dd10ab2efc4ce847d17c11c6e42a871a8f5305dc6ab8d3b03aa013439a911b09aa10b43d48dd48e371cfc3a68d3b02ee355c0ea873508621bac6af804d223613542ba87510ae61a344d195770e36353c5fa84eb2b224da24d1c73f0e9a34ec0ea84310dd6449a42ac73f0e9a34ec0ea873508621bac3a8913f0d1a449a39acd3b03aa10b439f85730e9a10c46af86eb10aa379c6dd873512bf379436e84eb17a51cd669d81771aae15c426a87350ab9215669d81d508621cfc3a686eb0ea21a146af857510aa19c470086dd12f9215669d81d508621cfc3a686eb0ea21a146af842d0ae615d46118be50dba37546f68de3180e4de44d187a989d637e2293c48115b112e62e887c2894f3fa46eb42279bae11743d4882a83ab1d340ea836b0e7e1bbc1138219036215cc93440b38d2a02ca24ac107204d118e6458cd083ab0754624441780c630620eac1d51ad5088621a85d90c250756231833d0972129c20b82210456089c2b98219035628f463284e3092a00dc2dc81d5053240ac3e688810d6a1b746af860f023e42bc6a541d5882e15cc113821903562b940ea8c01075112566468ce9006a06540958c5b0f5a42ec42488ad092a4ae42758ad483ab088420b84a70972089c10c81ab0ae63194271895f147a07546468ce919a200d40ca835318b633043d685270ef6357c640842b19b907561108417094e12e41138219035615cc63284e312be28f4155829d1abe21542158b7b02563fec3d68849092a13ac0ea83531a152dee64e83531871257e2b98a3d16f630044af85b9006e15cc51e8a41181a0ea414c93170f9e1e3c6318bf4981b0c7411385730e9a15d41a283692076444c6598cab09d64d02600c1771aae15c41e383c90ac52dee6468ce9006a065462d87ad217621244568daf25722b5666e842b1abd174e0ca8c8a8973105c25c81771aae34242b98227043206ac63284d50ba6257e0ca8c988ba732646458d3a8973478c69844a98b1a184a253c41702ee355c1138573043215c42be86910d2e1a5425481ab097228f4632819510aa12bc26a812321de35ba20bc2210e7e1d341c5839f094e105c375857d0d222e5c34b86950bf612a425c81951482174c42ac3311af5174e2b9857123c612bcaa98d02897315cc2b88b7a895305dc6ab8d09066635ea253c6d7044205dc6ab873f0e9a129c2548c990dd633e4302914915a912a6600860b252e379a253c22119f212c40bb8d57094e286c9b8938326fa379c6f18c890ba63802253c4b1074205dc6ab8c99032a12e463e93831f7a05dc6ab938326e208ac10c8575094e378c6f3811912bd105e36b822102ee355c39f85730e9a15c43758f0d181a105c25884b709964dc49c18c1b10aa31b46598caf195a12a42e98017223632f242ac17710aa355a60dc1771aae33a46848c8c882f10ac2fd8221082e338c84292971919105e1cf838b0dae05dc6ab8751045615cc2b880370b721ad445388af0ef61f44815829d1a7e352c6808061225a0a547ee801f08b2350c22e841709d6353c26a84a8981b088450d952119b22b5601b8544943705dc6ab8c7d143636d465f84b51a1237e250dcc7d02ee355c26384b7194a34246d548559a124df46f28df51bb2174c64245458ae615c46b592830d2e1a5442a44638432089c50d81450352313c1108cd50a8a00dc56a8d8d181a1e347ff84631b2a04ac25c814e88c705dc6ab873f0ae61d3426a8462981b00dc0bb8d57215a34140308c63010a0aac0818d5f0b7e364c0838c7b1c164da426a84eb1b292b562dd8b4b1b2a478c6cf8c8b1ad9286e50d8ca0948300dc14e8c0c9437089c39f857304321d340d8846302ee355c6848d95044233542b884db1b3e363434a80b30e1e05bc2b14221867634d411086e11ad508863a6833b0e7e1bbc62482212562089c2b982190ae2066c52089df054241645fa88c509d62b541b242219892066c11092b106761d3460d873f0dde35ac0bb85730aea1b8450d8a35149a183cad38c2298370cec6af8c1b0d621d3419d873f0dda0a6495892a90962089c6248193006a47ac19a83651b16281c0948347029e) (ReplayFast.packedGroup 6 0x5d437d87590e2e22ec441882d00ca1f02403c061055a201a413c5ab1fb1201e0c9803501111f9e2d5884a8f5316ec89047a189a637a23aac4d310da42d498d475181fe43d2062c0c504591d361cf86f08e8f3af47bc82ab1c651cfe1c390108e6b16e402092b5217222bc3e893648af70f5c88684bb091a15ea005c00b227101ce00580728d63002c658415580160552356c00b23f11a86005900e8ce7002c9a1466f80164ed22fac00b26d9006e005801a8b03002c8a945758016325a2b9c00b0fcd15c60058cf289ff002c27f456780164f0a2b0c00b29611516005956e8a3f002c72844bd80164ef225dc00b2b29067e005819e8973002c89b449780164a62246c00b0d4106fe00581be88c7002c6a4413f801604fa22cc00b1969111e005914e8833002c80f44178016232220ac00b21c5104e005904087a7002c84b43d180162eca1a4c00b20150b6e00590428263002c09842bd80161d52116c00b045908ae8bd953284332ba457141d5846a1e8488241d3817e17d499b4177942e140450a40d581aa05dc56f850915b905de287956a81ab275c4ec850113b502b62d592bd0d69018e1da832510cd002e0bb8d5703aa08641fe8d4b00c6002c066803f082610bc0e980d50c6208ac6468cdd1a1220cc05690a519c231c440d84590e363f9c6aa8cc484570754031800b1f7e104a06ac1d301aa12340e9857503aa018c0058413085e08646a5803f0ae24d4c11580ad19ba306c670840109d602c422e881b0ef6209c20a8581088d09e637090d484570754031800b0826035402482c321b9074e0318c990432002c0e992f505e20bdc68d822b1aca018c0058413043200fc1fe81d502ee355c3a385730e9a15d42de86230e4a191c2a28d6b11a61b840d2951e845711640ea80630016104c2178d4b18c234fa0e9c21907fa286a005c0630432002c0e9936118d9074e258806302ee355c2b88c55193102b60318219096a306a005cc770016357c05682190e6a1ea45fa400b801607542178d3e801702b410c8045250e206c3f6877b02ee355c60380d51a12002c6ec81d3190234320e9c1771aae34246038dd903aa011c3a8825d00da568c38d8345193e35d409a8cec801702b410c8045250e206c413877b02ee355c06a81f503aa011c6a5845d1bae4cbc005927919f5002e6a58219015a0114943881b104e1dec22e800b0fda03540ea875104561c6c7ee81d52b460d14036825d008e02f40178123026a0c8469840d580c63262056c219015a16b42d985b71abe075467c82c3227e3802056c219015a357c03186b107fe20844408c1b19f21a5497440ad83aa10bc603804700c6352c10c8751015a568c38d834501aa33746708c8d18360ffc22e881b0fda209c64f932f19a2331409a80bd223903560ea82bd20f102b60ea842f01aa02b456c8cdc81ab2b6466040ad980e07547df8d4b043233841ff90251bad018e0318d6a801716142c1800a80c70f4403182190b6e010c2698405103602b406a8d30815b209c3bd857503aa125c2178d4b0ae615c4130831d26b22ee46e093530b7a2f0c13c8dd703a6343c31195a30bb60ca42d24063843216dc02184d3080a206c41381d5092e10bc2b98571015a0f4403180d504f2301c9ad42799a9615cc2b88bc3265e147c22e8d7681ab08642db804309a61014410888110361fb44128697191604a46ef94eb07a6105a031c0ad043216dc02184d3080a208444088250f6a206c3f6817700c61a5c645812910da0c8c35b82312421018e1e882190b6e010c26984051042220440d88270ef6075424b842f1a96074c22c8bc30c2e035435b858300c61174005c4470016106206ac0ad0432134c0bb8d572452073c0fc8c790f0502b610c85b70086134c20288250fa2125c9a280d505b602b41e881d5085e352c10c827908b22f0c4198fbf19b909e666283351a3d02b612a82190b6e010c26984051042220441287b510361fb423185670d2e322c0948ddf10da0d2419186b704620f4c13c81d123a224a4056880687a308642db804309a6101440d88490d2a2d2c4af84bc85b7035410c85b70086134c2028821110220943da881b0fda075424b842f1a962b5403188330972568c1a2937b178611640e9d2731a45035610c85b70086134c202881f112a20943cd881b0fda1dec7f3857503aa125c21785e9028a352c1fe81771aae15cc2b385710c3202bc16d902105ea0b6480d83d10df619bc33980d501a60c04074870f039e074c0e8936708fe1c6c2b08bf3242a018c271937b10c6478c68144978d5a301c9aa843f1a9608640218d5f241e207c44a85ad092e38046448d2d0ce2408224bcd5f09761b7435693551a9608640218d5f241e20743bf85ad092e17b4a7586710d2e2ee2356cd4316f608640218d5f241e207c44a881d0efe16b424b846307da250441485ed0e7e2fd412a829f19ea2f6c31d86ad19f11cfe5bd894110521d4439f8d4b0d0a15d46f648299a9608640218d5f241e20743bf881b0ef6125c23186710bd633d497f8bf508ba380420c94eb00161614414494196f6075402587510e7e352c34282190086357c907881f112a20743bf85ad092e118c14c83ed0aea359433886170c7617b40728589270a35ac69f86ad08ba25025bdc463053207546a188eb16f608640218d5f241e20844408cf9172e)))) (q (q (ReplayFast.packedGroup 6 0x13963928c37093613926cdcd9b011546a62d6917b8b523d127eac25b073a09bc7ea51799dfe3cdc17a8e5ea2e348d48db9241221602948b882bb0e1545c68db923524820294311860f059e4cf44605153808639e28a7c4a71af13f3e1b2912d0e761d2c7e75139a97a0b3a773c5b51dcd44dea988e2c994f3acc6538f3e92534ccc4949507141d24a6494932aa263065c0cd8e0ca15b091c856512d8da20d92893c6d1235d448611192668acf0f7404e81a70ad6159a88dc5bd0c994456111868f0631441634781aa9803300402381aea1df1dd49d650e3804a0b9a85ac62f0b4942be80f82c69a9f353c1e650ad878215ca637c49d09f12f0e5e18c6ea14b51fc0d55097a9c2158a5e1cbc32295421e04991a8a10b06bc839c16b0431411e02781ae90db092c051919f01e203bc80d886ca0874f848fb408f811e026489447078b6e16ec8bc8ed6888b0ef43838444a083138c74d8a20a03f176c28f501b82ce3f52808c54509c5403e311929f22221c8437745dd809e1772805cd4324e940260f9949c861b0c341634ff186620cf40a145498c721522335c2df0cd53fa608882d5027d3f6e369873e9fb31764ac54fbd8e9e089427e4f598c5e082a7a6c15f005d37b63a18dec9e933fc485e4cf399e615ca781ca7d1801394688886ea979b0b240368bcc9c1f035c6299072979b0b249a5874f179938062fa86469bf3035c8394df58dc64dd26ecc62b1bb137b631786d09bd71c349eb46878ede1a1a6f3d23b0c4650bc35641c7866a0ef40e381c3208d37962b080e29bc70f6c10d8223254616049208dd49a0300746804d2b83ce158469586729bbf445414b4dd987760ba26eac3bd079937463b780a10d19247e39c891e9b831dcc25d4dbba0ee1624a404db5aaee15ba694d311168d086669482189a471adc147471f8e3e348a6d5cc33042a36aa6d8c387059d36aea1785930a3d368ea8282ca9b3f197c18081cb07ba3656320876f0c861c746c9c6d105790ede3a183b706c936361ee83151fba01c46ab4d8b80e20a52005c28d0602072c1ee83b505be0ee44e5800a9af70f74331830f0d5a0bb2656c01d1959227e5228bc487d742cc21e438f8ee60fac1c7889f097535de06c8cae8a47010c2914d75879a0ed4a2a4d73a2e20d9a07dc06d01f51bce364838b0de535be3b684ba9adb0e2c3bb4d6b8602072c1ee80f3048e442c11686b7052a272c06c92a29acb3f342194ab386de2aca6afcd8519b646d26abc4150529355612883a906aa08b26a7c331077932b60098cac9747341c36785a482ef05dc5108ba10a122e8a5d3c4230bcd2e4e23e8b9282ef05dc2878505174d33765b08cdd1759352e2e1933a9a9313cc116495b847a256a385ccab0879111638585a4837b145422281bc9343268423d89aa9a87066c0cb8e0e9a7f10746324d3b85c6169269ac483290d34c63b6958e9a5b04fc86f4d238e460af25adc0351bd524a6494837716b51b4636886cd0b49258697589609a3f071429c4d1b8b360cba687c05324f134361168d07031519be122866e9a171b5415e4d098c463202682cdf30629340e31185a49a0300940c54cfba5be138a67cc30103960f74311830d197933d61dd82bc99e70ee41164ced8a8a1692674c71d0e420af2671cd170786192a670c5c50c9933761bb8a1699b3198ca724cd5814251c2668c2170452047a666c64d0dfe1692376d1110dd91f9e36f87e6998b144c5a940db8176036a660cfcd086d32fe2f194b6997b32043234cb584ea1f14246835d0bea1692659c6d3031215847cf44399b3a10e2658c05124f132be14a81bb139608b2656c01f223932ae029865f2512329606f939b01c5328663e92db25011e363c68fff0009327e15d90fe80eb02f403a91ac9033065440c9087011532761d58d168e5b1cb42434c998c924cf43264075817a10640f5807508c5325e0c5822c991b1b740de4c89848a3f8a642c5c30c99320688883d098fb014c06f4c7b8572467263cc2cb18ef315421d4c718b5a4e2a636c1a703421582631c1a7034208b2630c5cf0b5a4d249094c5b849e047262ac3871b39314602f85cf1b61313e02393969893066c9e94c398ee24f1c3464bcd8c1a1dc48648bcd185f105414b4c1b8ac2037a60cc1bb045930360349412909f3d647a48ee3109e3c72603cab10e4d300600c80db0f6325543d842e585ca00ba5fad4a31ed12fce063822c97b7071429b4bc38e3a125a5cfc0a107a12d8e10b8229023914ce241853292a7254c96f4a058e761d2c34549d7832e275a0ffcb63140a07fa5b9cb9f06de2dca5dccf031ea52ece75b8f0905e63dca5cbcfbf247624ba5bdc5b926c92dc69378f3695d3193c27c4add8c46508a56cc3ef07e63d320f0c61703c12b5606380c3033d0cae1958a1b81420f3250ace671d660bc478349d9ab420f92414c36d04ee20a24ebc3472075257e24185388883185c2204953a3264d624a0c1c7038600ba494c36f06fa2dc2464c4b924ad2306138864c830306040a148bb8aae254a436c2152375219e1ed817d0459212e0ab81670ad520b612580f3045920a6157959f228d1f061c491da8a9306dc3ad8549244a23048ad47178b8645ba35bc07500e208b20e8c2ab1bd101962db803f0d2e0fbc09484d3201a322c3aa881b104208c486a81d10fda22049bd83230d6e) (q (ReplayFast.packedGroup 6 0x2d8c08d86810d061c7424b82bd01460f240058b630d021a0c4608a59124e1b4c4738d9294b3002c32085bd04be082c934400b80161a22041c0370105295e52e8a5706e22962469c1f311a501de03b817f0851409e2d788aa9f9f04c409f84e29c374cc45e44dd591de2ae26bbc3cd19ff0c941de4ca5a3363a7a638c0450b9e0a7c63841c38b5e070a628c21b1a9e035c06c8c50838700dc0e14c51939625541d44c35854a3142469c3371ba9228690f9268908f25041e6432d916201920e1c2ab2811002e305800a80c7411c83f400b9182018c83c800b1d76070c21788c10856002c30185f900c6211c12e89ed1f9a46040798f451c6251fc8cf88a121a618b4879832d1e4a3f3c19e8e930c7e06543d448a191823d142dd8f690cda040c6e28c35269e209440e87b5107e12242bb8f73237e3a4c26481950002409a423c1030016070c215842f1e8a38c4776872d8b760a749e6420788ba121c103932e8caf092c8fa8de48387002c7a988c100c641e475d8a051ed24d5c2fc866d0206070c2188e3128fe00dc03084fd0e5a3bb432b93231ebe117424388d3108e063470d472d9c621cb414e8f5f04324a6457241c38016230403190791d763da433681031e8a4d3c40e883f090e11747af81c311423fbc8c048a18016230403190791d7616ec8c585f902061c6c8cb9287237238c48fb865700ba22849d041c380163da4081866d1182018c83c8ebb269e207441f848708ba3d7c4128791008a442c77691b900ce55148f5400b8386230400589ed205a1dbc079919f085e51fc502918b2736018c8c08fcd0856180c2fc8ca521a618b4879832d06ca0cf435492f1126d32960e188c1001627b4816876f01e6467c217947f140a4e6c031865f251201e421585f91b8a10a46529411009e24de273863f10d244dc510400b838617e44608063001646045fc48a1854e24c449b8d4e8017070c0058063017a10c403180530bf223040718657a7362fe2005c1c30bf210d403180bd2a2e228413a87c504ba2304023811502261c6cad18cad23161a2c0058d770ede0f320e1d29700c6180c0e18431118210ac32b928320f23a94502947f0c3213f467f9143264647d4934529780c6070c460842b0cae4a5c941d10b118241e4336810323723ac47598e9f0e5a3aba32bc65705e6070c460842b0862018c83c866d02062814a3f84fd250615bc76c8bb9053a1cb410c8ae51e0a4a668fa9322a507070c218842b28fe281427e806304be02f402993d103de07cc941465783862304215843100c6442c83c866d0206195a941d21d24d140de32792828caf3864a948e2b1c4e46e43968e28838740dc460806320f2195c0e181031d3e485402f85a1054224c42d99027067a41aa81bc1c323d640da941c9cb23f147ae03180bf118241e45029529008e028c217935723d6228432c905aa3d747ac6b9921f11ce272a81bc063118241e432b81c325323a9c7529529085e33fa32bc1c31182018c83c921503862304031907902064a0c17981c30cae10bc70f465780c6070c1798ed9269e230483c8e1f10361dec0518bb9265a40da0e1d2a92532097c03192d7017a442c963946b2372070c46090790cae4ac475652bd884a00ba958c25f00c64b5c05e910b258e51ac8dc81c31142230483c85b3116620943c880391182040c502947f1d3e017c6ae85a1204e3aac0c6906b07520ccc1b446579182195a396cdd708ba1cb2954d29904be018c96b80bd22164b1ca3591b903864ac4885946b11424b1c4608103140a51fca7680370b6a3b7c95488b2a563018c94c910b28d6228412f92d7017a4b1c8dc81c311823894502947f008a4d3c954c3b5104a0da43e8942b19520ea419e94c68387371445080631182011c08a8113085e028c0498a0524fa00bc0e1822d13960ea44628f2d1e56117446952999182018c83c856f1182018c83c8eb300c6230483c910b258e324c30a9299020638ac772829d00be168479f5299817a097c0668047022a044c21780931d663cfc7728f4b005e094c9a785b507da17441da8fe910361f0c78f869d1ec533fe74f8bb919fe3ac294bd0790add4a1e127913a8caf41e470843af8cae0eba30dc61b19fd37ae1e683311bd533fe05a845d19fe375a941c2f31db2485402f829d0b4149ce4aa802f026206b27dac3db0b4a1b4424694808f0b0fbc3c24ab995722b3c5638fb51541499e22e9309040e121a2ced571142d018e305811b1f7e237412f8b632546462c933842f0146024c04d94290bf2487c63292730e761cf43ba876f1ae61c6c0798581079a018c17082df0b3a1692939d02d0d161c6c3a5865928460da2933c11b1f7e4a8c460842f0146246c5b89269075213f43a588a0a49b31d46b082f7199148a61ec83b507a60d0a621c5891885489619a833b06c94856a8c8f44a4233d0c7918c8b1d21483e68c8d6105e63322295c52b09c547e62eb86d4a3d723141d48930a037092c80d9102a3c7183c16744ef8b9e13ba8edd2d12375364e32086431562364a8b8c71d0c3e1932460d1b722e2460405291db04b6014430792a719a251fc34488c90b8a0ceca498dd11182312c2cd91390e761cca8edc0a5236e45c48c0860f059e0b2c8fb947f0d12374413a87c51192312c9fe4c598c36316249bc76f126d47463b786430e6546ee68c924d18e9) (ReplayFast.packedGroup 6 0x2cba592cb2b164a2c9a626c16702ae00ba61dc7c5189a0a8414d8c3a9e9f1b1c10f4a958a0e2a52669d539161a0db458049d1a2ea18ba31ec9d10c7931363e28c4d053a334a790c50718622a52789cf13161a0de44fa4f1386f60dfc4f34b2395f23dbc59148478376211a784ca8d139a0dbc5444ec184ea0a4420ac7c5082939ce2868b258a0e2c9216dc5930b361b5416d4e0f93d22c5c2878b10921324246cc4ab9887601dc0d548c1801627ba0c0c9e91626142458b400b801623040c08ab58b8a520a550caa1156a0b4c55c4de3ab4a10a26e2c4ab1d35343621992230dd533fe0e28280995703b496c4c978fde23ea629c86916cf3ba47b28f091eb6186c7a74b53958a0dcc5b346c19cfa3b7ca758eee8407300c6098b8d16ea2d4c3608202955b276c55f836f155914b627384e303d214b42b1421f888e325a0c0c18123de087a48dc2771edd121e1e6832528a9087e48d94070016121c0c0821f281645c210fc181090e246c0058d0d0236314c066821f07b2089496888d3079a0b548fa91fc98a7002ca3f8657887a47f402986568a8f4adc5eb8bc50a8e29d2115c22b24f5246e48d84870302314c1ed811b1f6647dca3f8cab119235cc00588c12a9a2fe49f8868c98a7121c0c0843c876f0f341db8cfe9237121c0c0891b001637143ba8cb718a6502c399491b91820ea448d8487030219b40818e231e6a3aac2d78037038630d47958fcd1db937161e48487030223041d4876f1182246c33681031c463cd475585af006e30d499e868d22d23b7227fc4ff2b161692637c5ad1b720ffa2f3c6cf0bcd060e0c18c6e974f395c2d286cf174d367e2b194ef0ab935467898e7305e23b026a5c65f2b0531867388c519d7a0bc47874927905e55ec178894e907f397c79a8f2903be318476e44878146121c8218181123e044c08a8047001623043368093124e10b42e1935719b634346298c4b1a9619348c0859b0cb22fe439991cb0e8208b441f8c511236077c7978edd1e6a3aac7968f2b0b5e453a493c00b090e249c32e8cdb022a410c0898753045a196c0498181123e34346a884291c1e46d4279856309ba561c6b5c63f1c3535460c08432924f121c04990430302247c0898115008e002c460866d23961a343a0876f045a314c625883f123643941d48edd1e6a3aac6388f28907f272c2c09289079a0c946f14487a866002c49386590302121c2e18dd10c99121e49392a30cbe2304ac1874b1ae6002c49386590cbe197404d8d0d0c9a169c629809325464d3432d87450e7a18c433681031ad64ea462d8099285e43b41e38331067a3fc450a90f3090e10a431f849d1c35121e03e90470086100c40e883f090e12247b0859722ca4c446a88f211cd601947a74d6b924e196c0c08d6a9a1b06046e849278016476c0c088c1123e3ecc95191cb0d1a1dbc6298c4b2866024c04d89270b16170c6868d6b068a35cc8ce918101e616041e683b505be3e7c017833d1b3e558c6738d3e9b3f18fc8b284e710d256226b5c8c121ca0ea46afc1df2489343600588c103023ecc95191cb0d1a1dbca1989270b8610ca458ce671e7e3dac7468f1f11623d92493cc4b0c9a4cec96d919d124d239eabd8e548303182c0c045379d663cfc7468ed309eb3acc772829b1e5d060627a9407030113d60c083c711ce002c29b818109ea51fc12783d71bca013c02985bd0c9a166c8b883490d06312c8fb93a90d020e1436a8d5f0ac624da27ac24f07ae002c2de8047022613d406b81e722e21934629822d0692166c81b44f580161a0c12793a907ae10c4023800b0b7a45c46f280e306920d6468084f5067a1f062718e9b1c35060629b88e7001616f40c080a328fe334468681f322e21934625856d0692166c3e086d49a1b002c47385370302028c8fb8cd128fe20b489480f12482092c2b085bd22e2314c6a7901a830314dc473800b0d021a0c2de88c11b3e035c0f391710c9a312c99d8d6b0c422fe40c08cd1057a44dc68641b383663892686c8c10206246c1d48fb51c463aac76e842b1a1906064738d9f01ae14dc0058c5301b2091c46085bd0c9a421c0178c4b03ce35ac5fc8621267607cc0668113086210bc7f48fb5064e06026cfc00b11ce14dc6cf91f7079a16f4460810322e21934625933b1a9e0ef496d8bf9064a246c7118eab1dba549c79c4d9f8016011c8ba88c10d061a042178115079a0f642de904322e2312c99d90151bca0af48ce83bd06be3ed229bc3c9079614da686c72d1e5114de4738d9f2302002c39290430e3a190434086830b7a23046fd9257232e3434a3f8cd1092e0af46c98c3704161a7c29b90531b8a10a47da824b1bca014c21a4fb591820ea448d8db79dfe3cbc76e8f2d0c363caa686c8e71b3e002c8218dfb1f92495c8c088c1022a044c8cf84310e3a190406686810d0616f433a85f9186e343419e83a905aa364a686cfb51a6634326cfc00b118236dc92083c51b3e442c52cd2572a69239e473800b0b7a45c2473c00b14b2046c3418b63092e026c0518681057a10c462d93a9085e239c2de8385067a18fc951864d18a6166c04c86d518de386a52cc8e7001616f452c91712335249e6b98926a337002c46086830d02046c5b182bd0146249c89bc6d324d143ce7308ead05e23c02823ce8b1d12081c7404a59801616f499d48e78016))) (q (ReplayFast.packedGroup 6 0x2a266eceab1cbe3cdc7948cdd1dfd33ee7898ef699bb16ec9a7901920412cb63448fbf085e180c305800b0032337446e8cfb165a1dd43458aa513de395c46f4cfb8d123efc66e88dd086210bc3058a0519f61dd482c821309fa27ba67dc8dd0d12182c4f788df243e12c443c8b0c99bb1a24217800b19ba33ec38d8d0707ae0efc35682e69a0f1a243058a0504e533ee344860b140a197c88a8a5499bb1a24218842f0c1633748dc8cfb0eea0efca4b868a99bb1a24218842f0c16002c32f890f195a02a40248cdd21a633ee33a883299bb3efc5574c81978a2ed423e89949067397c7978f291e563cdc4198f2c98ef0e247cf463d8b663a9c31e4c719d5e3ac474f8eb31887186c7524c3ba966158461bc7410d151c2e00580190e152fe667d8342975b3b7c14d8eac8d7b1af45af837517492e8e3ba91348d5b03043564b899fee212e425912096a7138c2738557095d250e7a38f191d5a250c7434ab1a0722ac24edc36528da272a2cec59d13b52cee896825d06c12cde29d8539166313542b24b0d9e524bd47554abf86f60de451a459d8b3a0de41bf8bac93b72afc577837d13b5257e29d84d712bd2c2ea36909a960714ec26a895e957b151427d4a0394063372555cae315562af257ed2bf19012bd65728a3124fa13ec21293dc827b04f41164ab38f8a0a846234ab1941e0db44ff4a8b8f8a0a6c6644a6197822f242838bc494ab13f49344a1d96a62872464cab313c123067bc8ebd1dde31c47a348bda8ba2a92436cfc50b491d7e3af91c711791f8e32784fa8f7b2bd4862473f893214d2385caa521691bee296936f09cd195e11e8a0e8a5738b4774829d1d6d04be29584e6811f21a42a5854d14f50236364949e80170234307800a811b195c097400b811e002c04688f310da04ba1eac34b02fe10bc0d8412f87aa374409745f78c861dbc61b8ab11a0d04be1ea8af9025e442c0799445011e002c3448cb718961c5c2fb828327e917de097800b1182237c21e80a51eb104be09783d595f2023c005860f27e904be2fb86890c623ecc1ea82750f8a097404686fb014a0a24143947f059e046c89c8051064e1cfc48d8561045e046c066947f15f202343f1800b1182237c9168b89025d1bee34483d50df6046c6258bf88df71a241ea8c4b233917de1ea868904ea1f142fb80a528fe046c8fb8c4b11920a5a2fbcc4b05210f56046946f15f20f52194c3292aa10e465d182bc84131dc42fb408d811a09d43e2820904961bec38582b905760e4489491f70d12247c0798c2f27e2147a385c08d04122c3432b82088df709d43e2806d23ee1ada104c08d04120ae415d811b0e16023415d82b918ed082604683d50ee20e2c1cf8dad0411195e051947f19a250cc32b8688811b1bec046808f00160e7454e824b011e002c051947f1532143498c8a928df70e8404640ed87b61dbc6c9868a811b1bec076910b0c1e023c0058a870c160232076c6fb01d904be5858b3714c22cc459d87bc81db442c0978da301d904be09786fb870e1bea43fc3db023a1d662c08de48df70e2c1eac08f00164fd20dfd111212904be88580a501db023c0058a8723de0236047800b075203b41e4808d152103b6005808f139a2a240ba83d5153a0ea435f83bf07920f1c5458a9f14aa1bec3ac8231036a21fa047c29901da092c57e812f037e2c0c61d8c430bb6023c9fc882d0bba3fe2416cda504961adc416829298872bf40df829901da04bc58187e315f2002c59193c519a52c8e6548eaa961b176c125954f233d023e12e812f01da0a64a9a8013003a007c04741bf825e03b41258afd053206fc83c833f2ab106fe57e891128fe03b412594330ac2092ca5481aa825f2bf4076824b053204bc591822b161a06fc94e817d27f20ce41b241bf85322bf4076824b166a460432f80f3236641dc9448051037d2cd61488c43051d2c8e076838901da2bf459180f3225106fe0df80e2964704bc14c82750f8a03b41258afd23ee348a097cafd053204bc8aa4b0da27e2c3258fc65f22d12c4eaaa8e10960741e4841811716052c3608b90dd160701548814afd814603b257bc34307860cba57ac7431745114e063845290d72bf4584886b15e92ad673c829f1cf9246e06b80d9005d03b600580ed2541233658d8b170a0e2c4a097c689227e046a076c0ed0d923c32076c00b15f204bc83083c9011a0efc076800b171103b659a8aff166e2c7c57b8b030d7e1d6407682770df64b62097caf9025e002c4f38b0d0a262c2a097c8cd05320f7c7da83a9156a1dbc00588c1025e237c48d85f90ede5114079902d11b230da48dc29907be0ea44f2820912362c8a55ac76f05324cf41048ab49f6b23343058dd09eb722e479448cd919a2be400589e5053227bc46f812f12363d66a2280f322163f3472b8f590c0617e48b793ef140a13f27acce5701e65114344843318961c5a466caf9119939ce21884e6837f16242c5957327de06fc1764b239dba2bfc13b8af6956b0a643448ab503bd2c063058c3893cb0de41b689e4919b002c4f88b3515fe233413a827722162bda57cc7710c16479220fc41f0895278e0b188409237451c406906d15f2144c48d89e295f32be4580827716452cee3b2875f1675246e4f5891b13c92cbe3a18f58965b0ea490f89ee964b2c945978b350a062cb2597ce730a02) (q (ReplayFast.packedGroup 6 0x35647368f51065a3de2563cbc9159217ac5e345d99e8622e475c43678a162f02032c8b9198e3af472a8e791d52019475742ef82022b1c177914b25463f6493442ef91d604045858ac708620bbc4628c7719c63ca2177c101158e452c2ed85d90bae31742de946916160d9c1b1822325460c9418c847718ee0bbc33a84551b6d34ee951900724d12b1e4758ac6862f4abc03692ad01e60c5a563cac71616040469d8d5f255e355603692ad21ca03cc2c49339062d34ee6aa8ac79a7642cc69d804d015201a4036806b161604040ef8dd3118a2b4456989d312ea3cbc285847f1596463c5634dd3809a02a40368ad715c934ee63b8b0b020219d479488eb19c73aac45c8ce3125d12f625e950a918334ec36e88c097b33d447758bd91ecd33c62cd8cf097cf3d0c97a8eb897b33c2c30d8f5c9737005c874410f97ce2e6c0878bd89b8b18fc2738e1a9b7302846744d899ef23d0c7488d891e45228621688a09b571a5c7544b0b875235545854da996322a3c2f58b1a9aab040432580a107b649a43698ce896170ea4080864b24d2487c369842d161618fc70d8d4b8e4a139a6a4c4b11b892c2e87e8b0a9a771b046198edf1d5a13bc74346c18b06173c3604c338b5a36e42024943a1e6250a139c27311712c2e63b804901522c2c19993c080eb30cc03a4717972e1c5a66fc3871d45337610a915099ab2e5c8b74c7b83e64eba62cc30b1b55310e0058cd48eab010c3aa4c3b8aae48125dfc4d32a6d235e2cd88d695672acc6994a8b951634ca4a7c94f105d2e5ea22801896cf14a426a858b08ae00942c684ac9297027c04b80a5003200ba468c6430c82002c00c85a4882b09d420a487b897e337a33dc6530cf51d461208da88e170bdc43d4161848a058225ec61d0979159ea368f9e8a5b11d44f645119cf23a041788e528203002c63b93950492159c475800b18ee0404216804d015201a48f9806d1fee4cdc91d800b09c9040612491ef020113963a8883e84e743cc2968d828203002c63b824904e6472c32e94b50cbe52bc6a5865b0ace23ac00c883f142a1d4403791ed0152012457a8a2717c2144470d84e50016159c475824904e6472c32e8d4b18ee197ca57870b0cda0404460483f951e2c5c4c28dd3161d1d4650a88d1263a14b6abd82f1129504061eb8c7724d24a84219842521e602a408083e9098e012470d84e30a5a3522139c24923de1d4438582491f6609ca3a8c7510e160dac124891f0ace23ac0058c770c6201ec13a90fd1a961a343ab876f189631ec23a883f22c6087410a9245254228546a789c503f60f8c29e88110fb20abc57a8a2717c22f8c36e908095eb2bd423e8bbf0a26287a57ac95d0a2626724e2c98f17262e6241fc3a907b6002c68b830b07820ee46aa47518492159c0058c77266e19748f9868d0152012424892fd18c91c2e1248fb30ace23ac0058c7700321c2c0268b01015201ac03681df15e91c2e124856711d61c2c8e58d4b03be30e4922470b8492159c475866d0e16352c41f93c70ce91c2e124856711d6002c63b866d0d1a1dbc3b88c4b086601bc33a883f052a49a49509013267e24ba124c249001610c421785f90c16159c3418c770e160f5c3a8933711420f1c4e2859b0c3e19042fa86d5067a18fc37d8e1a938b0f5c340800b0032446c2fb92688ea31a0423886210792446a385c60b09ff22841d44249801631dc9ca800b085e159c341875120b2085487a8249042608441eb84310bf2182c34085bd11d631dc00c933722e213fc2cd86230c8245bc38d9269248a46d42b1870b16ce27141bf922089ff13fc9344751801610bc2fc860b0ace1a042de8c77003219d43a888a12b4634cc93485f70c9a188c6db4751885e17e430586810b7a1a0c0058019266e181c31090f50ea2120c1148b97072227ba5fcc51317912cb621788a091a33abc74f8c431d6120ce7ad8eaa8e173aac72f8f291e563cbc77f8f2d015e3162146d013051a1a9a2b3c00b0032159c3b78ffd0d1640b43a98b2d013a0254419870b034e068461d8673037648ba385c5670ede40b4345883328d61a242178a05165a47a404a860b001600643018aa51a961d4c7df84312316468438580bb0172067c89a8bf890671a242178a05165a47a430585670ede1a2c6a5902d1f7e10c43368833034e068446688d111b920ce89a91e9106646e466e4c77802a43aa600c16b16491c2e00c922f1bde30022b3c68918ee1c6c2b3842f140a2cb48f4809d1f7e10c430185f90c16002c38581a7034230ec06f470b80164ee4502918b1e06468405e80bf0e162e8c05e918b11a62fe65fc88ef12612fe62cd8b2511ae0ef45fc4c778ace2cb404e800b0cbe42da489cc77173a34ea2b3c689085e281459691e91f7e182c2b38775049a1a2c82c81a112263c322b3c6890ace10bc5028b2d23d2025404e8fbf0c16002c00c88471cae3c3646e88cc99bb23748d08cdd19a6555c54aca951539395e00586890e360254218842f0c1628148dc8833034e0684468868b08e21d043568101045920ce8d088ef1065159e344842f140a2cb48f48095013a3efc218860b0016006448788471cae06942b38123031a2334935863f1d4e4e0477bcead1e8a0bdc7304ea79cf23a4c17b8e529caf02542fc800b00322e24ad18dd19b4a006c2434b2d80162cb4683c047262a) (ReplayFast.packedGroup 6 0x1ce408e8247079a0eac16f802f043e3fc2196cea7099649aa10fc48b02463fbc8a08597096201ac0c0810f97ea49ac9ba85ab1f6e3d2495a406b821e29da034c12f085a10c403293a5009a0cec1cd826718ee2e6c054911d00da01a423b883f015201a4036806b11ba49343c28cf307820942097c33d06620cec032839b07161b5c13381010d820cb421786e7269a4a8c5b1863f09fa250c44f825f0bf610bc04d809309c604bc01284a3244e47ec31383d2825f097c0178099043e04bc064824707a640cc50d86270cd50cb619d806507161b5c133807d07d235941ff832c8d830194133810118ee0cf419d838b0dae01f452f83ff07d20cb431f86c0928723744a18ff911ee22e46d546c18c0a17ec00c833d06762a8427384e30bda2374926922707a6189ca578cd91af616941e190968bdb2c649698b1687d32fd47ad432d8676176485183e9065a2244411934f24263952196c33d0d820cec85190d10bda19c419643ff885e0ffa52fd5a31ac928be5938481165126966d489e914be2f9c0a48e90916f026462d478598ee02a403492d48cff409443143e99e8a3ab47308f3b208e2fba07dc671145d019603292a316c603ec19d82670cfe0efc1f48784839b22dc46e8bf51d4e49ac93891b91a2219c478d8e5d24ce3c72032c065009a10b419d826718ee2e6c054806b00da01a433f83d7078e0efc1f492d5088e23740e69269021a237a032c0fb0676099c33f83bf07d201941eb92a30f0b15cc139c8dd2541019619d82670cfe0efc07d8c7705ce237419e8f9f1ff20e1495690a3066201f41398dc5085e14f40328f451d5a3c6479d8edf1e02094c136869707de17446be40659172019472a8ea91d4a39e47578e9f0d2e04a405786190f09260e4c1848115fd23068dc88dc8cff0ea407d8331121249a2139c33d0676099c2ec843300de27b405483ff0062230207dc0fb20c20ea445080fb01360f745cb9061075203cc0498581165a099c19e833b1b8a0ea41a283310202176445b867f15520ffc65f93b30e3e35b467a83cc81f726941df80fb01520134139467f9e7a1b7493543ff867a18fc19d90a306620ffa139c9a5077e485c1c2833b04ce09cc63b810108663174ad182ed2382237418a82230cfe27ba139c33b21460e1419e8267020201bc2178fcd015218fc0188ca704e623042ecd3750bb126964d284fe8953165425449a587520d1419e83310676099c037842f085a02a4766863f006236244d288c107ff09cc1ff4aa991ba3fe457686dd0ce22ce24d2c06f197e0cf4216863f085e099c19d8ecd06620ea41a280a9006236246e28c7707ba04044d2922727660af438f8776934b23748b08aed1e7a26924eac9d515520dbc55d4bd99e723a142698f289617077cabb4aa795622a9a51ece5f1e723ca453f8a3c95432f144ca8481178d249e493943a94ff45b479c49c39cbe3ce4794957d1e2d25de4e283791995249e26384c31e8123de47b8e551d7a28f475648f79172398461f8f468de72a0453f85091385177e2628e8f09963dd2272cd191a7a186c6a042ef9dd23dc414f8eb684cf139408082670b7a10bc21888eb05de17ec3798b631886514c18385df0eda549425d88f704be342247bcaed12ee55dc81c8cca8bbf23ac323929f0c424b6c4bb919d0bbd1bce13384e50b7a10bc21888eb05de1b5c00c8dd30e1e1db494895032232428c25d8413222218843118d5918e23fe48798045098e509a2efcd5918e243cc6c1829b20323962272c10104ce16f499c8267086223ac2728cc91a6e46ec45c44e5820212f4133c2ef0de20bbc6e9876d0de62c2c27280930142372c133825f0c4646e42338e510b863432133c2ef1ba61bcc58584e50142372c04d92a302060e6c1b588eb0dae099c1e1842d287a0c1c2ef8aa10f31177e050923d254650f42e186d70bbe0cc45ec45df91ee1db472889270bbd2f662e1862117b231c48a0957b053e12c401e8eef1db63b64178893e89cb374c63b84e50786345a272c01905de374c3798b0b0eda23ac36b90371932170c0268e510152188460684e499330bbc36b903708652c2e3b692af00da32fc87292ad0bea162464c43ffa0861b042f8889110460ffc73094fb1d590cb68238331067a2c2c6718e55198e3abc75e8ea9065a39e2671d57b053e3b8473e8eef19fa0cb476d4273a08e0cc419e863f20860ffc410888104e60a7c75e92b51d5109ce73e8eef260e3b6a133cfc504e639847568f0119c6099a139c2731caa00fc19e9020a08f338c7a14ca78a4e329a821ceb91e863de4aa38f22a06f01bc21680a900620124810c3311ff218fc4a182731b564352404c47b1011406e2898a74a0330bc476c5007929a3cd436e8f389ff33af47878e711e8e0bc445c4fe9925e237a7e2ce6d1d7247c42ec4aed942a3d6a4bbc92f10651eae7a18f231ef21d54748452792ee2bb44bb87ab0a4d3ed67e984769f3f3e7c730803b1d0d3e7e45c8f589eb73acc45c8f3e918318fc4604f59807e3952460cf5911813cf646f84490dba12c479e4f598dba3cf62f58f471b8e3af2789cad112ea120456742ef85de0404a0a4f0d94ee29b423d8a749e070df45784ea38bd63cd272bca770bd629e26e9c1010c95356663888b91e763cf476f8f3f0c363c02671cedf053e3ab25e0c7551d512c2e7918f431d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffe90f90b303be2b920e6c25d075a28dc0328a2f02260454049800b01f6011c85981cd118a4ab418b90e51e6a3aac35d80bd0b26172c2d7802f19420bb482d813f02723cdc1d58f2d1e62110478b41cd80ca28bc08980fb085a09740498047075a28dc2c0932308e6487c859800b01c602f41ff89ef0ade073449843ff8016170c4048648875b03ec21684fe827b09741aa875882631d2c6f6412f937a30ac23e8bfe81f704c4032812f012603ec1d692ad027a0d046af43ad822604541ee846313cd04c609780fb027a04c483093a90e760cdc335836286bf3d945d99442826304f41d68065025e045408983db027a024c00580470b020ffc0978065008e045408980fb07b604c4049802f0e0a04f4659835f08c6002c32580a12b4a35c48ce84290cea36da1afc065022a044c1ed813108c6011c5cb9187005e1d1405080bb11a504f619e80fb80ca04bc07d83d720c20f241af83c727521cec39e83bf258e0d6408a8093008e15843e0825b11b6009409e48dba60201923e0c00b11b5158600585670ac256943e083351b751f061a189a506b62c2c2b7413d87ae019408a8093008e246c0178de51a0220bc3e04139827204f21afc12f01f641841c283d700ca0454005804706760efc1e392c706be236a463c18f2ae91b0600581cb0d82240447988f5118e241a46dc0e31bca34044d2951b105e3a6c2718ac6905f13cc219435f81f604bc1e483598016192a07dc359146e04bc032800b06be231479a8f291e5e20bc07d8f36905f002c89f8eab1b0635540ef450b8bc633a4449435f86b204bc049850b00ca0454005835f07ff28dc03280471bca0624611867507fd0d7e51b8065022a011c89f800b1bca192c6dc835f06850d66097809306b11b0682387ef129e20bcaa582f311710d6619883a900ca011c08a81130f06366419d83db0a16002c0718de5017a0d6436089a52a36308c2b792150ce2063c6c18eba8f0709741aa887e8a170194023811311b628dc06b81cf022a002c0fc83cb0782192c47e87830a16231479a8f2f1e6e19c4568450b95ae142c2c0478383be096c19a802f099e07740918e850f063ca247ec25d195e16042c982ed062d236e1d483db0b0209741308d9903f2133c3f7850b920a236c28588fc946f0f6c4628d32825f0194023812e945f341c0324a1b8a122d4208ec11d146d2826977859b1a49279e18b939e93cb138c2738ce70a524dda4cdcb711f8118a61da88dc8c4b189431483d318b919fe33f934e92df2a0c4b78481150101ae4bb806a930f261c267497995be2b842408978930f14a474d4977a0e2266c23e8bbc92870a7c777493f8976355a48bc93f1db504d609a94e69217425c27148f79cfe2b3a464cc5d2a1522de5178986914325745148481144d213e1ed86c90be920fe84a864a87730ee48dc48098b264b6c8ce46ed8eda1bb23c2d54b1e891bae1bc836d14111b066dc864a8d7750b4928466b93da10ca2ecd4cf18c915ee4648a1c89473254697846b89a6333a22cc6c90acd0d3e1a78f08813701147ac40658136019421886f1013610c403292451142116485981de88b301340368d3b0151099e13389dd1e062b02133cc69176107760ee82a3032107767488f79032e48420c8cedb1dbe39f45df8eee82033bdc2648ea68137116439e806501364ea40c895030945026e04d8fbf08b20774951809b00ca099ca81890b020223142ce842f1936487c1f486691012308a22cc45908d63efc22c846b085e01942bd93a928a64a8c2eac73b14a915ee13383e908b20194485846b085e0f5c080801918ee2e6c25185fb0c0a1dcc9428213042a0efca1e84770a4e17542bd95a325a9175636b88dd1fba3f0438d84b112762eb447b92f51ff215c46d544a398ee099c235810118ba4a2c139446b80ca0f5c1338101086601bc23584a304b6012c0549453269a4a8c12788b7066a0d044748143200e18fc0728589292212745e444a388660f5c1f485d90dc61bc491992a320c2093c1df89ed0ae6175446e8a9c88d70194133846a88b311647df809b81360194378445984ce019448583e903ba026c08086f1085e0c1c0e6cccb29720de4abb409b839a077404d806504ce0404841900708b111ae8038f371e523cbc79a8a7f147a19c42c18c6e88b319d45f283ff9e6e3cbc3388f34877349447f741dd80ca099c0c883e9121607740e6434f93ca2bec1b989e6843f4bec1a141dd98ee099c08081dd173631dc00c806504ce040478985ed04a22a2c55888dd0d924a441e683b908b22aba0eecf130bda23741e090d305ce11d44bb41cd84ce019433a890a8323012c7df812f83ba02a208ec11d147e292a08ec505183901ae4cc8bbb08fe2f7a034c7450142353a032c06507360dac133810106760cc419e812f085a10c4034811d00d5063e338810f88d63aea035d3a51b964a8ca1e830716c64d34081818111ba2fd4753832d1996227c20490ad0322245c9d2923d0dae23745fa8ea724d64dd40e691b91bb252e4abb8ccb031e16ac58183e110221fd4035870f20ae425435c84d50d76229c427834f0ef6375cac2406b9d4e2fd41e6856307561384245806b021e04a47db411d825e10b40328069254650f421893a5060e4d34049804d06620cec1cd838b0dae0dac133810104ba32fc95690e5062e1bac84a80f30b12) (ReplayFast.packedGroup 6 0xf0c1e48bd7170e2e644d986fd10061da417a82d68a9312c436b81b90242192c46384e90d8e1454377885d0ee6208446c837906e6350c5d78b6102de481c8028a6b0a922ea246cce3f10fe06542158e9909b21e1a463c64b024217eca8195250dae231c1bc819b06e6350c727815f02e2420c70b8e1d04ca323c46c8e430856136472284771c8e3924a5c84eb0ee612ec5bc48d989624d4419b8e34918f192c0908e3f00fe065474c88c7085613647c68f9509d62f3a463cf9b09623e1c86a8697066e3dfa44fcd511df639da43fce3f1f3637f47c3485f8ca6301241fcbaf1b822dfa296c52d222506e6922883f159e217c9f189dd0a125494a8192bf15ce1b1c94882bd15e61dcc9f68ac1282e481c80983e7156e2e44575831d101a06e4848485f90be4a4436388f690bf192c9e7883f13a6066c718483f8de22b3c42f810313a63c4c47b883f0a1e38e43c384351592065426c8e9690bf2b3c43f842b12ea274c2878ad111ee2b24363878710be4a4493284d52ab62b347c8487f886a20fe56888f70d8e20fc94884fe8a93122c2a4485faa060c1a41fc6c7083a4a44aad864b1f2520260b88f4c8fe330c486b47ef8a8249648ab886f040a217c8ad47c1953233dc240830712e519ae335914a8f5718e479b47838b9e1f0a323d1471026221440788830c72191c602857724051d667e984668db31adc8cb46c19f9a4fbca1e405580aa432a358d0051f9a13dc27c85e327dd1a8e71e829d1de919ae2ed8b228c8f18e433c459198620a3c4f68291030e562a2b0c0f3285d13fe9e78ad089df3f4c238446395de12044c044499686262a097c12f089226e423f8bfa889311ec24089a687ff1b1c050876d22020af21afc50917a211ec5db4329950a14144e3431796522c745848f15164d09a62de85fb1979063e36e84ee827b0474602817681af035c44f40fb92ba2664284899681af29145e78505144d0356609907b181102ee9938474812711d4889406583e207a4116402781aa019421784310bd201ec83c813d0176035c049802710ee045431f9285125603ea08ac1f304d103ee0e5892511f6251c414891481af08a43a982250f8a4b5c23b943d1f82351c69e8d19241e186c66d8d408127019408a813d145e024c032846301aa02ec2fd8605085e10c402380d71f923794071949d0e0a086c05e80fb0c7e063c88c80a1173e35bc7a7418f8aca314a07dc0472b4603ec38d40d7945e024c032846301aa02ec21880d71bf21e7c31f889e8177019408a84b1027a035403290790862011c0c780bb004e0922188cca51dd90926071879f275d063e36b8d3719ae33240228d67272234ba05dc065145e044c049813d0176035483c8249085e10c40238fcf005e1c1448d80bd276211cc2fd86050bd24a144df818f23f60c441ff86c907162e7ca9295030c9618ba188c6c724ca2e7c325856306be4c448638d2902421b645cc418f91b20ffc1c58328817703542188065008e0974957806d0e36118c0548fcf005e1a8c05d83112a0504f6032813d022b0454683413f98ba16f45e187210c8d04f609f806501aa092462e818f08c60c5c2178431008e04f46498c5d2a1641e427f8561089202fc2c0c3c701c5112623984491ad515861d488c514fe24c458644ffa43e3192231c21d02261ac209ec13f01aa01941248c5d008e44cc9d8813c831f0f5c1ed818e862f0194517811301aa10bc1248c3d012610c47e7870508e604fc023802f017a246c62e950b20f20c5c224cc711ab249147798ccb12fa0cf41bf8db6862f139c27183170792158c24c9268862f356433a893106620ea46cc9268831f0ea451b413f81aa01941248c3d008e4abc03695a30e3602a4079858101f74184079887f01c6405410d80bd0e8a02846bb40d580ca03ec5178115250a03ec378833d062e03ec36b90b301aa1f1464a8d5b09de332206ac0fb071610b4517806502260454049800b031e011c9d2924701aa379499180e31bf60ffc10d80bd0d8e20fc84a862f166e26ec2048ba681ab03542c8914109621fbc47c40d581ae42cc0058df9123604fc1e092d503f20f2c270864b1f820354a8d44418ce23dca18bc0fb062e1bc21d6caad27da11ec4ea4317867a0cec03280cd05aa03ec1c58317145e045402383ad07ff038c6808de4875b011c3639095248e038c05d80bd1a9d0c5e07d831706761bc218bc065145e035c3cf806501f628bc08a81130126063c63d8317019a0b540e7800b0c7e325c48d81390f560f2c32580d4862f033416a800b0d8e37e484a883f04be0f0436040d581aa231c08e41d383de079c11641cd964227b20c7c0fb0de20194023806d0152044c08a8783062e439405e8593027b4fa417640fb827a03ec0e68065145e044c216804707920f1c005864b21664c8c0718473017a063c6da93f4831f192caba81d3031e546c95041d39996192c2248be52a36144c090810e827b03ec12e81cd07ae01945178115012604f482c83c90e76074c0328113085a42cc08a8047243e0d641d6802f0272276a1d6c00b017a2b944f78c232a3615bc498867124fd04f60e683d700ca28bc08981150126011c09e81d3a0c24ab20e6c065145e044c07d842d075a073400590b303be0ffc4628f351e5e3cac76e844103a63cda220c6711b9a4f9444484e90fe1074e0e984732aed)) (q (ReplayFast.packedGroup 6 0x4fc19b86291d4e44c4506957f1922066452840b383720154059907903225494a81813d0ee6543425d82ec827b540c0dc8055016641e40c885db04ba2acc1248343226204f40fc81ef03ce177c35b86d9052a4a24193802f00a6139c510413daa06549483c8329079a087c09e8aaf10a50926a81952520f206442ed87f704910ca66b78a5885db54d486b906101b90996070925720c2465a124c1f30bba495c4698d6f052908367a38e87213a3c620dac00d1b9106466548b12816701fc02a81b9016642cc1a09083066a00c40da820d0c7e06441508e332112383485c8e20841b540ca929083002e00540098335068242cc12d9107232e1b246b7910d202608348fd82ed0d520f0484b8936841b166c17083cd16a6035a0dac0b3066a0d04859807f00aa06e40da81d5a13e0a840c841b58166540c8418013220e465c364921b244902cea8180b2820338c470882f71c0d02ce0dc802d00aa01fc05988dd05a21b5c09f8337076a0404753926b1dee428c0cb8c912afe28a450581998c722cca09fd26b1dee131c04d90d50d2e3aa41538e20816710ac46e83b908e2046c4bb8bf4810b00e4042407f83722acc09f95032a4a015432583c91ade2ac202ac05500fe0664110805500fe02cc0ccd0b3066a04767428f291e72322c78b40b380aa01fc0dc8ab3023a02cc47080bd02ee1b5c5918e231d0a3aaca8b803504ca48a41a18f39258e3f0c43d8f3125be35bc1c7835b03a6087a0bbcc5d155e4282059c0b3126105ce31c8a52827b24fc1af9534823b2dc4059c05503722acc09f86d7016642cc83c833517b2270a059c5bd03722acc09f811d00aa02cc497411d84be403a059c5bd156604fc32592ab22e2519c1e58d6f0165035690f86c080ab0d04110884300aa05dc06a87f712610356421805502ee2dc202ac0d5009e07cc93c884300aa24c206ac84316e201560dc864b2a0654941a083cb0e4201541e185fb0b7a4a443618fe1068224ba03fd0cb068206e4115807f219502de09c832e80ff0664016850f0a2602dc62e807f27961eac60b83cb0786083203fc1b9005a02dc06a850f0a260cdc7948e231e723c5c03f939081ab16fc26d90ff03a902de0dc802d033202dc0da82490bf6143c08e81f3009e035208ec02d036a0cdc287851313850356a5f8173027a36fc70e80d50c720472124c3370a2605c42878931138602f412441b5aa4a0cdc02b80b7033217a401685fb036a1b248868b152026276ca4088ed04360ca40b783cd05be35da0dac5fb00ae00b40dc81b5164604f436081f3133506d60b784db03aa0a5492b8b70816f05140cc802d0a1e142411e851303724a44a81876d0e861b1c87c853d03ee0f241e18337016e136c02a89c2816f1bcc5d08b8b036a02da0ccc1770332432a1afc773043d06660cc864a8653143c284823d01aa04743238ba083ab38542bb86a31d8906662de92910d8a1b1c36187432a0600b40dc872507960f0c19b8fe10332035c2de92910d8a1b1c361817102be542c827859f0ab106663b6870f0a1e144c215938d209e136423880551cee1acc453884906be3e2c7be8daf1f1d01565599257127e2c8a016c1b9005a066402a83290b3a11641bf8a4d079207547cc437f86fe402c6148639079230b222cc59d068211641bf819b18520f2461686391c960aa470b4329944e432c1a0832880ab00b402a94150b3911665258a4d0dc217ac76a82a71c9901560cc81b900aa292c0168ea314990156194805521b90ca60cc8221845606e20ccc02d033242cc2e0822083ab292c31c8a4e8333289c0ea8199005a06e4194837f033630a42928c2c865307540cc81211e6d0b5e93b8c2c841b0834176893083ab06e401681d5079216741e181b9086a0b5c5918fcd20260cdc86542d783722c8c98f89ec83ab0f242df90ff0b3a2c8a0ccc02d119105de33581b8805b00b4378413d841a05cc00f8459052900b651382d7005a06e40cc837906e6192c09e86c72a4a540c377883f0ee62eac5b0863920260cdc6a1413d86e60de4a92950302ee1dcc25d813c8333432c0cc82d7005a075419484e90a0a29fc60745058dae29fc60985150c722174410887e86531b5c08e83290a0a308431c8f9b098e3e1a194c0d50c7238fc7cd8f87066e548434b8f7e83ab181416b884c805b00b451341998c9600b616b81b925221b1c364802d06e604f65ba850516f100b616b92910d8e04743a185e9037200b482b853d07960f0c1e489bf02ee1da4a8488110fb204f40a2819524ea390415884cb05ee1bcca888b8c827b04f437981d5171904f6282832903aa2e3a016d2910d8e1b0c16b81b9005a432a059cfc915ed00b6318870f0c0a17a4870938d005a251c8fd8621027a390471d8e370166201470990771c1104f64a3811d033202044d583c90eb204f43298bec8a4b18e471842d797be06e42a492f305ae0de41b983c916c10b5ea9286050a920b5c94886c325e61494a85904f2672167c40190b3085613bc35c83430e4a0f0c42fd2df09c11ae62f4816f079226fc5cc885f17751ace35c857d0d65200e6a592910d8e1b0c2fd860502be05c484187250ab31c3ca9284b10dae1374257895f254e354473b889f0b6e45da292c70f20ae38fc7cd81951d3205c42ac92f706823e547c380b31d8d0b5e3b6870f0c62415c381853d0a4a) (q (ReplayFast.packedGroup 6 0x36940d8824521822acc416807501ba01e400e81af108602cc62e90cf01da0a2c90f82eb11ba3002076c18100ea02cc0bb85db02aa00448608ab3105a433c6d281b1048a03740d788430372334c41940b3802206042ed8da504ba180c059865f154a3e7414840b380ea00440c08079035e02cc21a816b271902ce00881810bb636940d8824521822acc416807501ba01e412e81af02aa02cc90f8c01108603b446e40b380ea00440c085db1b4a06c412290c1156620b406e8079003a004c12e81af108605540598a0524fa3002059cb7102d60cdc35e926b09861b8405992f7027d01d600881810bb636940d88215035e54d48cb80750c0a540c36485db04ba3f740ccc167122501d60c091970022176c6d281b1048a4304559882d035e210c0cc90cf00ea458407088dd002206bc4219443044101d60c085db033205dc00890c1156620b48678da5036208540d7884300ea06e42f6822083732dc493586e1032106660c091972a6a00442ed8da50362085430181990cbe176c12e868319aa32d436691ae833300440c085db1b4a06c410a91970cbe3f74a9a824504ba05540764191866e04fa076ca0501da35d20c0c011035e210c352415581aa004412681b102f641140d788432a6a1a92008c0110de2075206ac3eb045500460aa8011033206e406a90b3108609947e0902309cd03560cc81b90bf60554008819108560a3435280d503010a363cc82658d8e09920c8c1b902aa10d40c88fcd0d920996948864a832310d400886a50f3210740c841b9919205520ccc0110c164a820aac011030205540ea86c70332441c0c49224833305540ea81b90d8e42cc30585e9002210d420e81990dde1dcc53f8316837307540aa88432166181430585e90022139ca8181990a7a0044a4194c3219606e20aac15500220602124c47701fa465a110ceb31c560a9c797415583aa17ec30580110d8e4a440aa943d243e1e1c06a82130d4a4a1454c8a9b153e511c546834f0932540c54b87c10a8238120aac1d50c160044215841d0322383c2c886b10c0a17ec360828d0cc61074212842b0d8e4a4490395250dde1dcc4a2862f05c6159c0b8815500b5064600886a51532273467b850f033206420eac011254106e64f889f313d6400c4ac41998d8e2b5c3778773069d064676192f51f0105de2df90fe80ff19a403f41698016038203fc0ff0635004600883eb00fd04f627184e709e25042099d131219501fe008822b00fe4912016cde91c21004603f92690022210c83c90b300fe00b40999107066a404a099cad70c7e04cc89888c511ca0f2451094cb208104ce76e8e231e52432c79c813300be550a099d0cd1e5d04b62ed8d26802301fc0168011026604f45188c651566064430185f90d621fc409688dd02ee0a340b4417791ba06440bb87f0825b197c00580190d0604b4676413d80fe04f49344169918a55cc945413d8266004403f802d0c0617e409e8169033206e4358830b0936335493586e113be066c08041b995ae3fdc2a988c48333180c2fc8169001600640c886b10616126c2d28cd502ef0b8c0bb90130da6487c14583370ace10ac02d4177921e23120b4c65f07ba002c00c88dd1fba04b4111886c827b004403f87f103224912099c01100fe00b400580cd026628c46328ab30322180c2fc86b10fe2197c944813d061601d41a19227155e4b7c1ad835d0d4e0af40e984170eea087a09ec65f1462002c7ee916101ce08549ae859d27b20dec1bc8abf0ed6259c23e91aa8267004403f802d001604cc572819124b6465c32f928918fa04f41858075033104f6005865f251231f42fc87a7086904ce0058603027a231451b900518621b4c90f8ad7051a0a2c20b842b026605569d7821e827b002c8774133803205bc0b882511965004603f802d1a663aac79c85b902d200445188c6516461fc432f92891e72002c53e90cb1d0a132c510412d8cbe1a0c30f86230bea1b4c6c640119c46002c00c86030bf204cc2d2812d0022424c65b412d82aa24c2008c00b0032169434884b11d5600dc12986810d0612342a2839106863c5c798813d14fa04b479580ab002104ce0058177126204cc05e8c7d03334e9c27341778cb2166c2fc86031e723aac2dc8e230016006434180e1205205bc1e0834321960cbc5208cb51db905a67558e231a6601fc016800b00322dc449786810d0616f43118f2f219a258445583911dba376491385db0d620a34ab94155a14202f453e8aae827b05bc53e80dd1bc504ce005848e81673adc1538e2c80ff2c040164055857a055436a402d805a0fac110802d80aa06e4016807f20f2064203fc02d016630f462e807f00aa06e40c89083002a210c85983350266075494588c48267170419a86d106c500b60dc802d00aa01fc059813d02660f1c1324133837200b402a807f016604f487f85bf026607cc0fc91310c7e139c0b493d88267015405988c504ce06e4016807f027a43fc2df85c1187a31742f48ab3049205dc0cc821f2a52194484c80a1054e14f475e93670265092619b804f202631940af82490e961d141b289db043602f46bb80a101c109262ed8c8f049202f46499231005d09267ee9257232d06661a18267118a0d7410f871f09ce31949ec94cf06f60de455f89c922ce28e209ed0ff0b7e17042d388dd24d63bdc16886e1098e) (ReplayFast.packedGroup 6 0x15ec7e98fec8eab3a347b58e2b1d663b942dc81951481063e7468f6b1d663d9c0c78ee48e1701ac6a34663832a198a379ce2d020e39aa375c8611fd91b0e7ef8e6c8c8f18fc29386470d864bd437545278a4e320c76785ab1d951bae6488e7888c70e7c23146cd8af611da362ce791b063a1a361cf431e8e3ab40c78e868d833fd42a346bd8af61c1423940a5814a1ae605180268d63137435184ae8d4b3af4777829d1c651a8ea6484e68cd74f6c5ef46638f1a0222327ce5d1ca6322c73046479d3e4bd476f4093812610da316cead1e860aac71245e798aa27b207ec47308e203f4aa64393852e0e4c14945dd9c1a389471087551c65169e13a87c48b3b3acc7b382ab1c55166e2b58fdc8b233adc7b882ab1c59030e06193368af703e48cc43338666235a2acd11726a5109e21385e687f708e41fd4553a63616dc9274551887a453421a45498196193a2a0c6dd2a8114ee24b914a8a6b272c1b44527990616e42d78fa68a4b3e8448e8fa3096a3eba282cd8514d913ce0e08534863f004c18f445995421162247c7d529a9118e1d0802687231d0c3a5874f07210a06310828088c30e240134459968a26545b58bc9178e1f9456444199812118460943f580ca15921f5c62122350f46241853a87731af4555438f9332034453a438396da2da423e898c811f023c2a88be286ff01cc11680c1005d0dbe36891a0818b0304062435f859a00421aecb7706de2e92194c37706fa2d7a18dc0d516210c5e005801911790c2e7498e8105ea394a176c0c30459071e0e383cc851b2e64a5d8be085172c5c587847d130908de120823712ad09a6008860f059909965218a4f0a0e294a117ce1b24ba143c2868a2a827b138c279813c84173f642d2820b157908064d482011362140c4db419988fa0664286850117ed08062868501136906e6567936315a50666929847d0a0e2faa0c8ccd32ac905561c187fb205503b650e86eb0af5035653780d1132901d62df914080c7432c08e401180ea018c0768011035e4e3421e4075a8b20042031c011035e058c07686f102aa03b403a8063200e2a72031c0d50322006400881af068203b40598075028a43040cc81b910ce08bc0318aef15862974578898108c61dac91b91df01a2205410294f880c708040318df484031b8ca8d41b992fe295caab816b200e2b0c4c08ae30a9a46c20cccb71030224c20aac01100ea05540d74063816606bc0c080bd0496018a0c8c0ed0d1105ee0bf921f2b160a52076c01102f6500400880ed033206440bd813f01660064a818fed0c4209a20bdc191033203b400881af016601d40bd908b236600640dc85270c62210c50a8a9b12e62a441fb8a8c837316f4807417b802202cc8948191002206bc09f80b3218203841228c8902ca06c48fe817b1b0e10d20c8c19901da00440d788430bd202cc03a8191211608048b081b92366237454c8a9b12e62a345438481048253cc0114201802203b48458191033206bc42185e9016601d40dc91b311ba149c54c8a9b12e62a4454687670482194ca79867c83730044059912900224eec0d74191802206bc03a8191037205940eacacf1596140456441b981da181400881af016607540c080ed2116066412f8075037208048dc862d243219a488885db15fa121c35d4201802206bc03a819903aa02cc0c081b9108608047898bf51d66315c79f41b98a4e210c5fa8a8e832306640768011035e210c09f80b300ea43040bf834b191240d47f9842b0321066630580ec827f085c11281b081db04fc4648011035e01d4839800b01aa03b400880b3003204fc3408631035e210c03a90c102fe41947ec822f042e09142fb918f01c2446c30f8621236a066454c8a8d153e2a5c98891c883334c7450a413f802206bc03a813f02ab40d40bf9072827f09940768011035e210c059807502aa3eec07088dd033204fa0aac265002206bc03a8155037241ca132c0ed002206bc42180b300ea458c132828b11ba2a647908a9c851700441328fbb02d1099606a80ed002219b40d7884300ea41cc13288dd153a2a3454483711e6e3aac72f8eff0c321c2a132c011001606e69df906481db00440d7807501da07540dc914b21ee41ca0eac25f016606bc8d99035009e02f44aa41b9802201d405981af108603b40c08155033204fc7898bf4833305f456b81770321055606a8011035e210c03a815521ee184c2df8199153a2a34544837107ea3aaa0cccb711dee49ac37084c702d62b8a0c8d18f0a4e0fa2076c0ed02a9060612f804f017a4b5c4aa841882ab01d48428010827f2a5454c40ed8c0617e412f80d5002206bc059807520ca085c09f80ed15ae30c4369828b033104fe30185f904be188c34186810b4a15143de40ed82fe463c1688a0509fa3f347fb8dd481ab00440d7807520ce41ca059c21522b101d606a8ab3030202cc305860500ea03b4364950319d2192a076c5db21ae540c67c812c80eb05540088ab30302176c0598da50c0a06c4122825d00ea1b24a8183d1090d01d60aa801121822acc0c085db105a02cc3058da50362091403a80dd00ba06bc421818d21ae03b435d822113122c1c4c1836d1e6e3aac7118f39219a16c43c040ed830200448608ab30bb620b405980751b4a181436b81b1048a037400981af10862dc40b59141032102ce00881810bb6)))) (q (q (ReplayFast.packedGroup 6 0x4d641e093a703d207c44f780731b0e061499394ac830b14b40c284751a250cce19e8331067603741f686890c16183c1d483db004e10d430185f90032038402d83330da62424212915d24c2105c01783cd108e0b8c222433387da1a24139c60b24d1037606e83ed0eea0e641cb80190aa2180c013868b086a196418b8333121903761e383ed0eea0e641cb839b121e1a24013868b086a2e04009801d01ba420ca5782728b2f21c422b8a168aa30fb43444237aa5e08dc53a45119caa398472987a91cb90da619893a700ca242402d9578830b04c41b48223030a110c6c344afa5ea18f476b8ebf191639ea033c0670d2e17ca1f6c0db07da0b1415f8527012e0ae403d82990c620dac1cb839f06620cf431f85110416154436e84af16562e944d78c150ed24a3c1fb80e917e248645aa44af812e53f432541bd920e3cfa04bc3ed01b60a6416282b9057e025c336839f0dd2076c29384e90c8a154428884af083a1b7492981bc895f15442cb8f3b095e3b7a374c66d012e036c1f682bf05720b1414c84b10866107432284b105320e7c2a889a30a21193e9528eb88c8f009424e87e28c8b3d9c7728f3f1d66173c6419349167d165e6418de91d5e12bc74f45519d7237a47a145119e8e37a475e44af912e35e204bc0db073e0fb404b91a501b5025ea7e80db07da025c16284af0866192c3b88924895f036c1f682bf058a149c25880a705320cc419e84e7274e27bc105896101a239b472a8dc71cc11286308843c88df35c495594670daa33a222cc41d09dd0fb622c80db073a0fb41cf833d067610d43f2863f0eaa34fc29f4459a9fa0fb432544578482256a209c80b08ad0fb606d860f087900b60168e2485b745ac257420b84163ab47438d151e31082e6f489131d79036e06d82db0c16082c00c842f0c9644642de904f28ce4ce427283d28417036c16d860b00321b9c37483ed2232082c19f85bd28ce0f4c69b89111b063322105c0db05b61b9c37483ed0c161c3c36b820b09790fb630585bd0dae19146788e01253e188442783d90f8a34dc12a83ed1ace311c68c8d41098e16dc02f8dfd007202d440d88210ef22204091832f256a34ba16dc0db07421fc2105cd371ace55fc64a41a5a2c6362c18a40db8416006422c873d0e8a1d4c29d84a111d611840138413034e068404a809d034a10cc0c7863f05b6144429f88b712f211bc20e822d040206ec06d891512dd116610584a108c2009c0d2863f05b6297c28883c31a0a1162288c72521191286105855085b7192c105c20b00320b6c2fc86811006128447583eb004e43940c687c107861c941e583311be6139c31f831b0c9d1286105801905b61a042fc8803067a1c941e484e7075232e431f85f714c10b6e10586430c821dbc00c8433087a23cc475846114be1c941e584e7004e0b6c2118391218a234425285470c7e0bbc56442db80de2492105c20b004e0fac47587c1031a118452f82db039e0f0428892d10941144647590a30c7e1444323842f223618846ac44a18d5a345a16dc20b08c2297c1988c4b05b6009c1f588eb0f82006404e8095108e06841e683d91a72353c31186ad10a6446c01786bb253612842cb88b127e61e02492cb810d190fae0d2802685b7082c1cc8026841724941cc843d05b60cf40bf86810d0616f400c856d19721f6c10586230c3e353a16dc33d124a0e6421e8389086a17e48d182db048a06ac03b83eb08850b6e34183cd05b6446a327c64f1ff1249621e86810d0617e400c833d066249a44928d9907520f1c21a813d045d24962de8275276e24943e2820a924b09d43e286230bea0d5c09640558a8a0152358c6b118c914462888c9121e524766f585628f83069c06682d50f81245606888e6922737a45e08e789217004c00f842089cb1f142728d46920f13247464905873e219a3e4ca0114211abe7598e671ed63cbc7a585b9007a1b847dc87cf0f921e3c3bf8cef1c5610c49768f66825f04bc357853e9203404c63248e1a7e61bca1b7c8e106dd23f67b38eb305523cba47dce211c32383413b903a91f3025490e48f59332141c4cb47818f022152250c565094245923c0c781263a3b4436e8f7091e750643d34109847e462408448ed92161592379c6f31ec92386424912691b711f42838bb691b3152427c40898f1e003404448678c221bc2401c3db10cd1e364018b728d9f2e5c66f46658d9e1e32213c665084d189e8ed924c8b33087462c42098b320822176c62705d911861c3846091a7097c68148c78032002c49c48bd8032002c48048a78906257a44fc60d179917ce1f785f290ff1d2c597486d89062c0a433c76f1b25214e9688de69093098465a48438992368241fd1d10d1120ce0058a46905b33c49f587771a15201660582cc8a7f26b429f89a090070df45ae442188421b322a4c21b0446152229fc4810a7d1fee7598d831e7d1fde5a089f9169d05760b6815d005d1fc6013843c8fcb0aec15c843c817702ec03f47d5a99a263a187c8eb002108de11e823685db0c3ca17428185020bb430347c18342027460d47bd85062b5a2b5c56b0f57199c7ee43918e760e423d3c433087a01bc87d4799848225aa368c6d1149113de9ff84f68f1b108c27b45038a1a140c5e744a1804a050c25084568f0f087467f84728f033eb436e8faa81fb11d44f680fc8eb3) (q (ReplayFast.packedGroup 6 0x61688382750f8a09742de80a30016040c87f818505320aec1a192db02e2142c6ce801d24ae2ba438889290f2d217e2ed85bd066e212442f48d1814a10f23cac0a306ae32fc1b783a924ae40f2372c0a508751b0666880308d3f029466846838c424a022a2c25d02720d6c5f9802e8a5705bc1a14445852a165405b43d18ca611ec9c3436f8e861cec20a844486931a544a842e18c1e09ce2fc800b0c1624ac3418681003209cc170809708620d242fb88d10e4a1514a25833d10660f2c27087db0d820dba1a4c00b05c2025c21585bd0c9a1884a1c82730d024cec096860b125600642fc8937069232dc8fc84310f2a0f4438886e516621a7c29546e58c160f1c372469fa7e6126434f452b8a563d921e8d43900160064a2084f90752086c1e3833d07a24fcc3aa85630a5714ac98e436f8de60802170c011004e2e8c13995a3085e182c2de836f11de0b821b7c00b003216f42fc89370022009c5d1809d012a10c4139860b12561a0c34088d10e4a0f2c2a2892709ba2f6c2a383b91e650b86326933b0c4236da139c5f9001624ac34186810b7a00646ca82730022009c04a809d17460dbc0be88470c46187c6bb801b048a497c17042738712002c04b842b243e09ca49cc855138a0dec98e49378c3e3332495c60f001624ac7de842b085e0fb4008492b8c16183c1ed83d7001624ac04b83a9086242cc65c891120e524ae1eb8225042e004451b81ad1f7e2a2c839491d8572009a48ac5bf10990aa61548ed2922716e401b82a72055243614d93649213066c04541b580be1682042c1b50109148e0ca8522920f31b463b48fb857e00c2479c0a30fe123b632392bc919b1f545cc46e5a3f215b41d445738eca1b9227fc05f053a13fa160c2c10ae522de00c8017003e40a48e2420b899e082a458c2c9004d225e14c80270455114e83a845303f5224e02481ac8b4f00c42d382ca90e30b3c008405580160152435cea91d923b6a174c2e911b905766f7815d18c9213e0c68026905b0de41f2480b90ce1fc2401c86700211fc601380108123028c04880268fcb028c8db802702351f8e0518027023d1f061eb83db118900fe01f8c2723b90ec61d891d48caf195c5cc823b144d195e12186568f2f3aac72f8eff21461e5a3c0c491298640743bec60529c51de605291a68d8b0b141f5460985720faa09dd0df21c204ec0d64573856e0b0c13444ff806e4c3a09ec13d1c5d138e7918e2105563aa2213c4270bed128e73c8e9105563832222c35705210f86070816f23fa0fb2175c4ff151d08360299014827b06547484121810e436497640e38c560baa034c2bd06ae30ba018c33d005b046c03482bb005a02841e58397073e0e1c160836b006210d43a284e709c604f425140318142372c1e183cb1bf63f24051800b0b7e10ac0299141264647dc36685ff10da26fc3aa8ccb29720f84406880112fa144ca1f402d823601a42ff860906620e5c15d82c10532002c081864b0242115c8fb863f041600b40e783cd01c60eac018863f0d8a20640ca820c8243002c32585ff0c12028c02991f728fe1d54071824727360f040fc923f0ae6510c6659529176606542bb81211d25038e1e68dfb01c602f42224745814608ba391c0bd17f91c1e051926880d301a419d8c7880d30cec16582852736046c5cb83971f9201a402987e48a1752ac28582968dd3460c4fb46d597762f545a3459797d218e45f2413d827a138c2cb84e680d34a9c48d802f202a02f403445978b2e1c7a34fc5df10d1191601a90da8c7b0fbc030877c8be316c42d48f788bc7173c13f459789e2178434f86d48aa34eac2f8454382f24a32125cd490685028e05194a504960cf4852452d90d62a4a288c5fb29d20f4a257d1e91649128e391871f0a8a47e224acd330946359a237d0af059d115e3838fa880f3097403c802e818f031c22a4417990e45ec7d385b11f49021601c929501090da62a190f086670d841b285e322750c5e93f8f3685cb16dc80b42e193fa339459d41e9876a346ca1141b99dce3aec2d48eb8830b11bca388893105903764388456817721c42cb8239132101ce7a28de91d7501561f6818502d60e741c4908d00aa155c2a88073085e02ec067ca0523d102ee0c2816b00aa0fb41ce8389211a155c2a880731f7e1f040e783a1031a12c446690a31d4e324477b40738bf209140e784e3031a12c400c91a30fb632e421a91f50ada01cc7e681e912aa01dc9ac8b812106569422180bb0eaa144446085dd020e261202ed0691c1901560c2816b09c642341f683310d12180c02a8499062e033c2b1405587da03740c2816b073a423427186890c0617e419d80e107120e8400c805514be10bc04a809d00ba1dbc38183c303720f7432f871f202247e20dcc68b1ffa3ec4a4b94ad1ab10176476891d232a0f3417285a480ab0fb406e818502d60e7484684e30d12180c2fc8331067603841c483a1031a19b42588019234632e421a8fcd00ba1dbc38183c32126015432e865f1f62525ca5681b9095e06ca02ecfcd01c2380c00c88ed237a24741e685a508860eac17081b91b0e428c3aa8511041a0174224849511f638ca0f4c013002a005c6c389e50885061606e83ed00321a24307860b0c06009c1d4843507b60ccc0b784e709c606140c4833b06d106160b784e70aae138c1d483db0032) (ReplayFast.packedGroup 6 0x33243a981b10c4e04fc6ad8c75007a15043e2413f836231d409587c51ace16e42188c471a8e017c32040ad82560dac0568d5b0322054409f81a9192904fe09580ad1ab610c462381911ace0dac3e283db067204fc69782178dc2066c1a38a068353359c37080ad1ab606440a283db044a04ac218821706d606a462381930f8a281c1a383351a5d06461b592be82a31f1413a8431058e04fc3e040ad8bd205446978191192a4b846a687c50546173c6b386df0d2a12fc056419186d61f1413a83db07ae06c419c82c90c4e06420a8c7c50fce359a095c853192a0b5406684951a6e0f641eb92e11a9a37dc6b3812b0b6e4034410888102a24b94a964495992a34dc24a8cc90c4e1fec97a4495892a34da16acd3719ae0b5424ac33b0929214e0d88d37068233243a9862718ad064696281908aa3017c01c85ad0b9e1542331c0350cc5214636f82ad25d921360c993808aa71a5c2a9482d8af611ca172c04309a60b922d1c4cb032a00d42d147fb899234da054c0a501511fbe3ba82fa8fc70b840a642e585ca4c6a3d5c5ad24711d2600587488f333de434b8f228243018409046b98d72241a3c7c90701bd1d8615f80268be7117430b85f28d970d5469146bd806a5022345c9ed232e10da33bd06d0fe64122114c611045116562ca8b9d0529191e5b384d52282005400b8a088c1b510c005828a811301045bd900101121f3a153c2a72001020e800800d0105168e0948697223d0d263e688810f9e010434a88510691162609688528ad70b84378453f8a7e44ea210c0391ab908ee11d882c862b005c3234021804210820c0c5a30629037605181808177037405d412d801604b2277c2950b2a09742c487ab051d090e12189bf01461e6225ec4810fdd0dfe02386bc84bf097c1bf419982060662247c2471bf110860098420878b2e5c2b543158b2a1b2a139c74304e50bfe247886285f71a34169c2e10d1509ce306839f269508a61d386f0812f19640058c85012d075698e8a15151d04b605286232a16502c99c40d5825a184439281d501aa16f4308822905c20a644938aa10ff508a6218884d035e08ba06ac7250b7a0b84a3393390bd218c413182b71bb60d0418a84cf178e2c445a28bc90caa1d8417d867705a622745c287df078a035417f41d5825a040c05283c903aa376c1148e231e5222fc2db8f3884530adc051861112522b5c63241d5814a04b40818299023647f485181d51d5638446248eac83ab47f40ea8d831c4a360c7a389130f9e1e3c48441d5a3fa360c794412d8b7a08a4139950b1192519c30f876d1ade16f4a339339119204b425e83d7042e34cc553813f07aa23ac54581d4897b542c30f859f0b7a519c464904f25560af43638011085e029447584ef00d613d40ea422984e6036e25e8229042e16f499c904f0fc6036a272d43d01ad036e06d842b09c9235e170868c91a34aac8278c1f08cd20ce12291c48807170c973414b8076100c41287b5007e003c0a5474f86862abc96f4749a3fa06143254741a0a2112a160c0510b820b04072472787a60042357c04727cd19060838a18884f002c00c8426837f1c940df84dd28fa1d020dfc72706821d24393864105c2190c419800b003206fc3b7829921521ccc48f8fb3267a401c92494c510aa1abca118a148e931c9c19f864105c2002c00c8643037e1c4441987490cbe19747e894230e9e215414588498c9e1b74630474f9ed63d9c50a86dd16351d26170902e8e4f51f439387418c820b84321800b003206fc3b78733093649a2393c72509c105960b289488d971b2c69a470ba026212456b44cda2260d8a0d8c4cd0e16028c8df81b11a6e37dc1a08cc9067a2d6459e46ef858a009a266c1b11a6e1bbc1a08cc91ace354c2668de88ddf0a640d88cd70f8a1d243a083db0e9e1d4c89f833f0e4e1bbc6b38d2f1aa6358469983470e261b845c14753853224441f58a8a836306c43858229042e1f8a385c1f311a21d4c8d695a50e1506c646b81b1014e10b47de9268836306c41ce892b11ae06c43e28275044a1d3c632833f249613f2495c16f19a2038246bc7410e9e518a0d8d2bf0362235c05382250e9e319421684fc91af06c4112874f09b213ec05392688363089410b81b107b60f5c4948d3291a31d4c3a0868d05c21d4c61b457d8b0615f41568d9682a3010c8978150917f0a6415b93a100be3b7229fc0f30fc514de1d086f113c622fc12294370782028cad18431085e0e84a8192bf08ee3efc31f8537068614fc46b80b6917f0e84890485f80a64f9a3cbc0a3189d1ba65668ace85db11c417684728d3f237429643dd8fca06160c280a507ba0d042d3c33d10e10f761e58fc900164aac0c280a50d3e0f6c1ee8af725660f6c05185a728950f761e5800b07b6495c6b883dd052e06140529505227d1a7e34f83cb1f921c9400592ab08164a9c3419173030a36e4ad480a509c213c421d46e780620b3a34fc18511a114e60998cca830b1c84052811b0d3e16f40059467030a1b9c6e580a500621c94a85861f209e028c16383c9068209bc1e192a70a7204cc4f48a27144a283c3748a0a8dcf029400584bd0021061600592ab04ba22fc13a87c5183e0af439283c907960f0c42f81850d921b4c383450b8146002c66594b906fa25f20c2c5bd0bb6234c12e85a5014a061430886e70021))) (q (ReplayFast.packedGroup 6 0x3bc111821511fe0ccc1448fdb085210da003c25b00a202640ad94988007040c07980f5022600b412d80510132000c05a833b000e448c8894007820603cc07a8113005a096c0288099000602d419d80ef0446085419383330f3e0a64111810301e603d4089802d04b6014404c8003016a0cec0188327162a0d1410e800701c6019c71785cd1c4d038e7b385cd1e95019e08180671ef23a447a88f23006a4dec030947480cf028c00585cd1ea63cac7aa8e890ce2064c36f8a50800f00c419d80670c2a038c12c857f1e363c8c78f80071c41038e09180e31c6238ac7138e331c4217c46e683ef18cd038e0908f691e963cbc7b58e8d0be2038a091cf771ef21e647488f511e4617c49bd83ef0f7d048609085f10b563dea090c0071ea63cac74486710326366a003c0071e6e3dec74980e383261b7c32240078ce2370ca048889006a1fb474a80071d05019e649812300cd02d605680310676048c1118215043a2cd42cc851f1b3a0a642c985cb06820cd4033c14300ce38c47178e2b1c4e38cc7108e1f0be218641f78dcd04b2319a033c0671ece3da47a58f2f1e3e3dac7888f070be218641f78c6710a1019e0338417016a06a40718e871d26048474441a99ef63d547a3812180c21682071c03501c6134c2e9884d1e2d038e7948f3b0dbe048205acf791d223c8c2e98f4280cf416cab680671eba3a447a88f0b016a00d412b863c80cf019c3388fb708823cdc7bd8e931ea613445ad406781c6019c77f8f2b040e3cb2071cf7b1d263d4c2d586bc80cf17c46e18d9b1112064c3bd8e8b1b1e3a22018c2b720f1000e018802d04b6014404c811301ea028c19d88ff2792039414c803719d6038c21581a90362019c0018ee31c52085c78e40679eaa3d8477780671e4d000e11280030b62070a112ce2b1e3e085c77240038006070e7a98f251dda1174033c34705fd000e30b80031c4e388470c845d0ba20964033400380063b8422e819b0dc228d2001c003042e3c6a001c45d1bae20c44158791106e000c67741b19c463cbc79b8f171dba3ce47958f2d0f96096434b85d10b6217ca0d4c05104b603d410a932322860d040fc88bb08a5038e089802d00a24f2407280370bfe038c21a419183220ca4510419186ba28e2071c02d0676096c028809901e2044c07a80a30852038c93080e7826618fc51040e3868200b201bc0ad11f60b32018c335005b02b408980f501e603bc005802d0ac2038c01b81a90062039c00580f301ea044c016856101de038c01b81a9053203c40818599057606448098d87038638ac7b481b11e95070e0058037005a158407980f5022603bc07181a90576028c3cf8538836316d4ab3419181e600b4077819081cf002c07980f5022600b42b080ef01c600dc0d491b905ce0b440788223042a039c0518eb31d6206c413a859905760ed475580cd162a0d94809873b1b0e0be482c8eaf0fba117483683050fed06c60568113001603cc07a856101de038c01881a9815a162c2c986130a220042018c031058d064617383250b3100de0168113019a00dc7598ebb1d7219c407780f301e2064416880f5001606c417c82cb0fba2a8ca8a8ada806f021c12980ef01e6044c078802d0322158430a91b905ce0b4403e80f50016040c01b8c451c6238bc7158e290ce20fc41da81b11c420b2c70c8aa315b6173c2f78bd508be2224448888d0fd61f0c42288950d361a64244863b0eba1cda043c5b50b5e3dda01bc02d0ac2164c0898215010e070c01b805f03523bb201bc037010d070e0898103038606c44558ee4838719c407780f301e2064400581b105962b420d8c5610b2608540d4c53f1b621662043c0ef01e6044c078802d032215842c982e701ea08541da808700c2017c7a88eeb085214fc2cc83872025064614c932922a9021e0819030806f040c750402d822603d40798215020615bca94802d0322546c0d4853f13da164c5dc8061036200dc15581c3010e19c43c4877b1b1e416c7af41b1805a03cc0d489ed1772085429f85930ade0644a8d80f501de040c75d8ea50ce2081c22a8eb08353044ca94856f0322546c016800b0206455418882550b9e017c0d48ebb1d4a168433885a91b86186490a8903117a30d444480530f86026401a8e79066e04dc754869d1d6906a60819026832302b401681132a5215bc07a80f301de085410e800b02061b64188805f032210ac5dc81a918e200dc14e80870f121dec6eb8f0505e63d7a0c8c0ad022654a42b79215005a03cc10a821d0db203c407a80ef0016040c3cf81a90322361c27484570c7e22cc410885d0362065473c872d1cf906c6051800b1976145a0c8c7cb18e2064414e83f8835302b422a8625002100b6089952901de040c3cf81b1005a485414c819100be20640d48e78805b06c411180a3085618442ea802c836302b408986e680f3448c03c41a9853216ec9e9819b12620aec1fc41918b424e842dd8eba805b02b4077879f022615bc07a8215005a41640a8c50b126104fe2dc808882571e343e48a34815b02b4699833b1ace332409f8c950b7202b469983db07ae132c0a88d5b02562dec3e787cd069242ec4408d4d25c234bc09492b520023fec36b818d188e0b141d4412b825610c44884151999204fc64a85b900821f1414f826b0f9a0d244408d4d260e4b84697413f9ace) (q (ReplayFast.packedGroup 6 0x61c0eb43df8b5a10121edc5b72636435440e858311150f660c291fc8537035c491822e807f01347df8299004e091402683d900320dac01f81e7085e085c1ef84f5004a0dfc03594070c1624e201fc299004e01341ed83d90032073c1b583f507e20a6c5d68ebb1caa16cc27a806b085e0f7c07c80ab08e6230401f43f18532009c14c83f087eb3a7c1ec8299004e3bb472c82f71dca17b41f8c36b280e28148d0949f11dd0f7e04e80951bde1ec2046c36b0cea023455343db886201321ecc29901460ed6013836b00210bb6009801d11f10a1619d85c884a7182c8e541a78eda44040ee413982fe0914091889320c9036630881b0815f17a4057406380c62b245e280a3014a036412989fb0a2651fc5aa849f143503661ec80d9050a028c09c82ed102a21d40d391d317950a1609c83d9162203641da828516ae2d3431c83d0876b04e406c80a516220f6407a828527322992129d05504a50bb63b4823b07ce28ea142c28501460bb482a8a4485db0f445da428580164f7a09ccbc50272094e0518a4482731d140e582ee81e7000c08f40d980162f1a031c7e503960f645a280a501b2028ca4e80a30d820364079828304a6002c031908f22c20ed490b406381461b0406c80f30506094c0d38475264604e4031425382723cba0d3c00b211d03ce36080f3062632c40d3413987be219c0c840d981e6028c12383c1014a48fc9c486c101b2506c141828505da246c0dd825302720d0c6ed80311009069e0798dcb034e0c4a1ecc3db07b20fbe3f48b9487b7028c51083db20c233121edc0a314250f665d2906116a90f5e9298c1087a712bc46f4395919e3a7474a43698596179c167436592da29b423f8a76815b02b435c435d815a1b2a1a4c0ad18c502de05680b6866702b42224329815a1512192c0ad084d0c360568ad4860b02b46954069815a01a217fc0ad08dd0bee056853a85e302b41fa425f815a097a09cc0ad02710196056806485df02b41ff42ed815a123a173c0ad1a59074e05681d285b302b42fb42d5815a33a215ec0ad0e3d0ace0568de4854702b480f42a1815a1ada14fc0ad0d410a06056867284d702b43374257815a17d2129c0ad0ae909260568570846702b44744231815a3f8a0cfc0ad033d08b605684b8845302b424b4225815a123210bc0ad088d081e05682b283bf02b41e941dd815a0af20ebc0ad045906de0db8368818b48b424c95808037422c8878327014634840eb81dd0e363efc036817d072a1b2400c88350036212c10f950302ce068c062859a83bb0e5437841d784520e5400841c38cce461a0d8c0ad0e4d06a611e823114e9069e052830c82b708cc11a8a0f0146263a0a5c40b00b5031605680c524e5048e056824518310486a0387f0821f44f4078c2e12059037e0be801a81a716c496740878cba0bea026c0df015e01340908eb92a36052c043904709924bd2043c0af01e20a642168f5101be0484026951b1d723bac0a580272aea1a240518087130a11fc58c4087810e010443193051061013605680df015e3c2c7758121053203c401381df0342069c051801901a63d0c026842d0b863d44aba861b1eba1a0c1408095228207142019485107d034e09081df053203c401380a307fa0fb2057c0af01e20a6401381dd024206340a581b111ce070c823852705de075c64840af83ba0a640788027024201ec0c6814b01be06c447381c3208e149c057803b0352048c1788e9f0e4a034c087412383ba0a640788027024201ec0c6814b01be06c447381c3208e149c057803b080a20943e8872501a6056c4438e9f021f173c6358c3281a71b740ad40af8076101440f889510422174412879b10363f9c0d480af11ba043c09182d92412034c07485eb22ae146a0eec1210362239c0a581dd05de075c0788299004e077c1f595750aee01340518019012a20cc53a41dd81e20a6421681210362239c06f81a9004e028c0ad86dd03ba55d410382f11d3e3abc392861b08063ac2103c5ed15f22c6a0eec1210362037c08788dd2aea1a243388b188387052c265815a836302b407880470532009c05181210f1e077a0d4ced9053e3a9206fc0ad024203c40d480470532009c0ef80a30d5a037a0d4c0ad02420a64078802703be052c0ad84cb01461ab40c688e7007606a40d883311e46327484e41b1824206a475c88e7053203c4013814b02b6132c0c68f7703ba06c20d4c14b0242239c01d829901e2009c0ad84cb031a1b742d581c3021e07740d48ea9256a04a496641dd82420cc40ef41c3815a056c0a5812111ce00ec14c80f1004e06340ef84cb01461ab41988d1707564274754829f1db506c69718f2283530a7c17b891682b7048475e89431ef1052e07882990242077c1f58ab51d21050e344806a82430a64859833b06820cd408ec29901e2009c0c681dd0239044e0568c1a81e34554089812101e1048e0eb814a82430ab41508eea8227455470c8e2f054603c619d956881df3674802911281c749448dc82ec816b1974928824880cf029421683ec805b0cec0898803000e096c0288099043a088c19a8143005a000c2e380a3228212744f7402d80a203bc2c08223066a00b483c82b706c20a6400181130146040c30888791dba388c79b81b51e5100b6089835f005a044c0798438805b0cd412d8051013203c408980f501e6) (ReplayFast.packedGroup 6 0xe64832410da03603164788a7914ea071453b8767042608c44e081a90a12143c5388a6f02f6296c0d380c51146229443a88172b2e08ec1128a68818b043453c8a75038a084c11889c10a1229c42878a6f04a623c40d386c706d629dc3b3867d0bd242540628e0504e629a2086c10d14ea08c44e0850914e2071453b86510ca61412139c77329c5094e3638605081242543258284834f1e04786417b821a02943608212821b29e4109810d14ea071453b896d090229e411889c10a1229c4363850f14de06a4109836b0ece23c404081a714da05ec32990ab01d629a43d291570ee6228c3be867d018a17a484a41a7846227040408a75038a29dc2408a790a1229c4363850f14de06a447894cf28ee299c245849907f629cc53184bd0cd2069c53d423184260e8453c42258ee61df436383a30a7a031484a886501b6301a062c53d27e6031424c86650905084e53c880b14f2071453b8a75042629a41a58a71014625b48d885010a7a29bc3788a3302d639ca109d08b14f1071653c81c5042629b432e82528427071410982250462296a112c00b12da02041124213838a084c112d4071381084e53c81c504e6002c4b68a7508fa0904855879d20da08c452d82d914ce06349ae8a5b0ee223c4109821512762c5413a8f6f14c6197c8b184bb044a009c3158601066a08aa16cc29926ba093401389c106e6388a139c1c5073629e20e2c1c514da29e432e87e3127907160e2823194f2183c3788a790ee229d41d389c10a1229c4363948f04e607720e2c00b12da03ac53a847d14d21dac53c8a5b28be270403f860b14e2071403d8501146629ba0e2ca7901d629d423e872903070dac378417b92da29dc3b48a6d06ca56b2086c39f14b503fe31c91cc80ff29a4051896d01fe01ec053807f14b6299c90f86d3299e10442178a6d084e24641b5837b14ee4d2c53c40ff94d203fc53c8485087103fe53480a312da05fc53a80ff06d60dec1b88a5b14ce2b5c36993a3299e09d45318a6d01d20eba07fc7650dae028c4b6823f07ca205441d80ff082210742098a6d21ce29da07fc765014625b411f83e51026221440a887514ea05fc8f4850d14de043407f8a77214e120429e93f30e6219e431890f881ff05ac16c407f814625b400c817f00f602740538a5b06da109c536849f241a107453a8a790e96143453781830d990026004824d074a0f54319400994f209340538a5b014625b404a809d00f6006453a8241280e29dc72b94d914da1074a67817b14ce3fac53180ff001201fc11881c5264d0b6653a817f035e06ac8d187db06d60934534843f1c0a0b642628a6e85b329a41b582d90e96523c20991e8887f028c4b6817f08fa463c53642d9a1ee05fc478853d23b20b649f9441394f21d94051896d047e0f9440a883b10ea29d4208841d14da03ac209842708d211943a8807b0a1a194421f853d14de05ac3ed84450e7e4fca222c07b035e43dc47882d985b21dbc02a8409180d10e653b834b82fe028c4b6834b082210e424f8a6c88731da4873883d102e3f2a213c23f01d6104cad690ab18fe1cac3ce8a791072479c1a5441388fa29d21ffcebd1c6613fc77743f99f7e00421c6ca610a062f4c2808be0825b04b48c342ab849a05f41c640898b560aac04443f58dba01045bd93210f9a160c44092b886df13bc02643298d820b1a173c4b105ce3a6a12bc73d0e96095ca85431ba18a5142140c1ef05010bce0df8cb683ab0754406428d9ef60bcc787426b9bc2430a107c8a726bd07de20a829283970c040e5866683e3485c68941e386de013203ec07d041d075603e8792833f01f443e41918322454c7564191808a01047434123ab464412063c17d0245030e308887080ef078c310800b0c9a100c88d85c507da0fd403b86f108660644061846d083a031c63b8b9b0f4e279463240c7886601bc378800b0d5e006404e8cff04d6067c8e584e7043e092c434831b077239d2061c3f50016100c310911b0866064403780770d5e0fb432685c5189600642288fef08aa031c0618429002a31dc09c817f046207dc126852f1aee297c02681d483230fd400584030c42446c03b83ed0de21abc32685c503c6472c05381f11fde064457641f7a3ae2f6a0f8c0a70806188488d843307da1bc465b846d083a07dc303894b03e21a8c1e6825105ce4a4a0fbc44d0d6107c6303894b187631920c8c60d125e0a344e2885506fa535c4ae40778c42002c1fa840307da193488d8c4b03c6006421983f907fe07dc0f8855d0a520644013809d0f6206b42268076832307dc0058e9b03e210cc03783ed0de21abc2e291cb014e027c45883c10686434c7f48191200a42c419443ff8aca0fe63108cb70806446c21983ff07f20fd40f18563237a482c209956301dd104e037800b0032113440443ff8c42155c6cf9353083a104a1fcc40307f205ac8de43f98016100c310911b07da0fd432685c511610f6e36e83da87eb100c310911b08790fc6219949101de431445841e383c6002c310865d20b63fbc340864d080617141f683f1125e285432788550dbe3144a3043f1a00e2c6a0f1c68127490606310800b0032190c39288d70cba196c3408aa508a252d406385590d4e0604a42801d124a124a0c3c1d30799045617091ee81330d4c760404f826e013c05194bf022a078c0f5891b0132))))) (q (q (q (ReplayFast.packedGroup 6 0x132c7fd8d91109e38aa030c19509960222000c04f1d1a018419d8f2f066a00040084061809e3a3419d8f2f032e019c79f8c8b00c1019e0338c731dc9019e0278e8d06763cbc26580b11c56019c0218f3f08623d9c6ff806080cf013c746833b00ce3cba058c04f1d1a0cec797803500cf275c030c3351e3d013e1a080b100c2019c0278eb31ece16bc7b586dd066e3c7c95a88af11521f443bf930b25da38ac2168f4a8163013c79f8eb300c237a4033c2990b3a0fac47e404f9b9e013c7b284c31ed5013e0338f6300c20cf447e84b11d664df4323885b0b1a0d3426b851d016207d402780e081633d5c7b48e671be202c40f04067896e3daa030c0611ec6019c25a84b301ba3cfa033c0611ec63acc19e8f2f1ed61a542dc86e100ce1ad471588ad0862208c59f8f3e81bb4bdc7b240678b721b8495d891280c33acc0308f6500ce3da419e8f2f1ed6130c37087130d6622b445788230fa2244c71580dd08623cfa06ec045080d019e03080dd026e019c1e5827907da028c052811b030a516a06ec0dd04f3136448a40dd85c201847b28eb31e7e130406e8de9053208840138a5f0036433a06eceb309ea37a2030c06101ba0a1c7b58eb31e5e00649be8f3f008a373c2de8de904f23d6c9b584f50d2228542ed8d02850f4df41f640dd814602948df811a80c30cf47b58eb31e5e037479f84311c5610ac030889881bb3dac7598137098e37a497a8299044213d45fa856f004e01242ed8c8f01b901860308f4a837b23f40de8e8c84ff20943c884208427084c1ef422586623c7a109c6dd1b4d06f67598f3f18823d9a000c00106d61552000ce2b032600047728f1f02520a6415b8f67037a1b8c1c087f90ffa1fb4447857d064106f60008ee5056e06f47b38e2b032600d478f8129068a376c258814f0f5e1e2c4038f4b1b3a000477280351e3e04a40c984b1029e1ebc3c588071e9621643bf87ad0fda1b8c2be8519064613a41d5931e837b3d9c78f8129044a3cfa000cf1f02520a641a380011c5600d40c9805f04264c0a000cf1f04ea0dac14c828705923acc21883470252051479f93f70f8e1f3c3e987ed21760c842c1827f037a065c000428785863d9c2f4836b04ea0b241668f1f068e0a6414381970dc60e043fc87ff0fa642ec00085e2850f0ad477282bf1e5e3c7c1618f6705320d1c0a281bd032e1b8c21683811e9655243fc4257814a2d920d8c257036107366b191ff07bd0566186815881df028c00c88610885019e143835907da0cfc2e18403003232dc325871118962a94170853301de0a4403381cd23963ecc57c915506361ba4379897a852303bc32582e107d610ea077c35900320fb42e184030e22192c170933b050e015c077843b11b2029c57c926881df0d6400c83ed0b86100c3888cb7271a4cec19f80572496057c3ac83c501dd0a1e1ac83e0812710dc0498d9c83db090c8be8a6a828305041a141e581e2465a0ebc1e503da075a140c76d0e05097617b8eb081334c74859800b00321ccc0268fb3123e225c04c86a8845b1a0c8af8470841311047b841c3938a46141454177805a047a0b7c1ef022501a63908068805300a428a415188620042098c5bf1c1605bc218828928fe10ac2df93d1264637ec05e8749026221fc27e4131851204c4859833b10ce1c1a098c2890e92014c0b7843128fe0acc12793d1017a0a1c215813109b205dc27c86110d82028c0a8856f13dd05460a8860c82ef0cf40084131851205bc21893d1017a495c00582870262004406d81c32a6a0e2c0bb41c38146002c3aa860d19960824abb41318512014c0b7843128fe0acc12793d1017a495c6fd932323ee002c21585bf0bfe1b04194886d06860a040988297230e0cac0e141318686487c10f813126b2028415e84e082df10c4144947f23ee002c14383cb048e05bc9cd822d0c96047c001860d005a1d5412e82a3232e246c1c3832706850a2614384310856014c42f80e103e607bc144801121664e5c089868f0eaa01ac98e860d05c254a4188829d18e10a2607081f90b7e0f040f781f305120adc15d83431c16014c270811306b64b7a144c60f053203840fc81f3039e0a1c218842b0bbe01ac7158e8d1df2198a143c287003210ac029885f205220b2143c42b086240cc07a811f03de4c8a142c2130f110a0632583d9148d084e3e987ed258648aa078c60f002203c439d82731712568c2ed865f195a002c00c8603013a084a139c60f0fe108c68458026844b16b44214213973a212c2b385a505c6458a104d06b2a51071614c860b041244ac148804c834f2b5c144870a8313069c4a681c51636069c4a6818883773dec36f8f7683130ed40d3821306d607141e0822505920a1c16786cf0016006404f81bb24d2062490f841d00160a040058689239e215450a4225876a069c109836b038a089419a8231056a3ecc1b14253a02610a42f084cc846344c4515422586d60714109816f06722402109c36b11ca24a40e2c1a706d630e20d4d41f13c20df456241a78c1e0ed20bdd05102f618142fd844a82f710f421d8409083d056ea679334821b27a431c800902b6283c08691cd0e5e53d48ea880f11061c6436e8905145504362a78a26818b41bc46a407f8c1e06fc3434009801229c4062850714e900260628a75001201fc28989c0801304344e08009049a) (ReplayFast.packedGroup 6 0x1b44719101011a18c403492ab0e4a139c14f833d02e21d2c1e4880310ce005c07d408d8502289437e88e32202415c29e8a27075601b451483c913d2283c0fe904b13ee485c665407f80d20fb2036c12100fe289c08f860b045e49a4170808d13a61dd41c283c913fe01b40928ffd143d04963058a2b0ec6002c4ae824100fe11f42bc886f20da548c48789f6823f02344e9807f0eea002c4ae8241023e287c23e812107360e145159269045e27fc3b183c900da15e4437906d2a4644f44fb4121811a048403f411f801642fc03483ed086610743789268811b01fc3ba800b12ba183c1cb83bf079223944f48a27141628b4004823724c603443ae88c31fae18c485f8a1e80ff283c08f8a270ed601fc1b58125011a060c515892924d21b6c0ad920728421ef456b8a1f144a282c4fb82750dfa32aa092c07f06d60a6a03fca27141e451c40a88750ed6047c005895d047e0494934822f00fe01b42bc8af51f2e1074034843280db238c29e852109321994036840909b901fe092822f24d2289c08f80010ede002c57a865d217e47cca67905500fe0a3c1924125a91e1dc408f800b0d0a01a41f686f0823f182c5078a270c1e002c4ae88e30cea17e4301811f143e11f47029269045e14f4170806d0ede0492036c52100da498a092c6030bf2301a08fca2b144e183c4e985e9141e49a40ad9055075227fc86b89f704d201ec41441098212054400341098c1e001a077c0c9088503a60279268800f001c0348689000202648039232800f401c052811b01d210ec2e38ddb04b647dc05180690d12000404c8be5145604cc8a480070022082408f82cd12fa07ac2f287410de903a604c9007059e08ac56940998de218440a8409783965532047c08f10d102464c68b6d09022dba034c091029a0b84803812b00d2040c00080ef10a902460a6836b00d2040c00c80010b860b840778099019a038463e925b079602e465b8c4b012e1c5c39991cb16861d5c4e280e9021201ec21d809106760da2048c293012102660348103029a0004077828b0256215417085c3013210ec249833b10924cec99e81bf0b1102660a680ef05c23ecc095806902060064000842d01324e341c68c81045e177c0bf90c50ada157ca0884a5107d0266034814d085a03bc08182e102560004205815502b202642018124813300642e1876f107e4cf40df849b0131049603481590256040c0008af5144e08e442a8fb306d600642e18631196e049404b8be30a92472c27d922d138a1c445eb813d0df21b743af41599f66040c00c91c3218a50d45be84d5107e23820aac10310aa444c93488db009a0e7456740ef80d2040c170812b0032170c32e868d0ede12443268403089e50e4221842d042a0e34934840b01de48720a6c12b00d2192c1e580090206192c1e580e1000248cc03585ed045a034421586c28257000403481030256045436b80190b86192c6b8946726721a0c1e5893703be0024070806b0bda116c485916101a20e4c7328e5b1cda3964738804d265e35fc413412b8ad601a408180190b8635c449b86f1086218440d840fd91ea267207dca29143e283c1e88a2680d301a409580010d0604dc4ba806b01fa08b4215804c80d304ac09b85c30c92187c2cf86832672519c955800100d6242c22c822d22c2113c7f6842b085a085403480b38de202cc93440698c9601a41658fd501f504de2e1864b014a046c1ee8e0a8257002c0958637133a2664286899528fa5092095c00b0256267c2e184030c9a32dc625861d0c460b84336800b12ea231c0008fb3009a05348e5827501fa26744e2899313320f9c406906d0a1a3dbc4ca8449081606948b183c5042a0c540af917f24d104ae00589750ede0b8448f804d267a10544f6919d0875049e1e581890c95049662588d2820b16b40e6404b84de012c00840df84920d0a00bc0a50032242c05481590dd5004e00b8013073a0e1c0c540dd8c4219343248721030102c68cb954d0d0901e656b807924f90246026931c8113280c095847b03fd020e00e801310ee02449dc821680fb0f2c004406d890649b2033c9ed22d211da027c7b9203a1274366400f84fe37f2000cf6b009e3a340078f3f00ce0004715819519160892000c06d0532009c051818d00ce003c79f80011d6616e40278e8d099632440e780e107da0fa2036c00f1e7e013c74680010f423aca033c00f1e7e0004759804f1d1a132c6f4804f1d1a3cbc0008eb309961b8439a8f1f04c2003c79f92431c5606f414c84f5004e01b4ad1871b0556037c59f882111021acc387821e801f00040338083001e10c447e400f809e3a340008eb30082019c79781970b721b8443d8f6306860c742658d4516f6055480087c70f9e1f340078127024a3f9c85d88810ffa001435986b507020ec411a91d50b0a1a4c1a28811102a1d3c3fa807d1e0e0d4418182dc8107013c74680671e5e065c37080011d6616e402084cb1a8a38ac11080610106244c15381551ece1f3c3e68127024a08fc09890bb1102399c00286b3020a07548ea4067809e3a340008eb300ce0a645bd87cf217602247158ffb02520892044c001009e019c21882b9031d019e11280011d6616e40278e8d099604a40338fff21761f344568b7b110e4ad498386d71ece10c409885bf20ba2fd417090fe80cf013c74680011d66)) (q (ReplayFast.packedGroup 6 0x1c403340db8f6a13240024091814a000406d80a71e26037c04880e706ea0db491982311199039e00080a501b6029c78980df012201ac217925101ce09dc00c807b0bd20abc3eb87f3228a047c092944102fe33748c7412597a2265c2408bce823f118c052800101b602740538f1301be0244035842f24a2039c04a801918ba48cc3c383490af619dc5ef866b0a1a510424e8aa081cf2d1c5a484811315037e00080a501b6029c04e806b085e1184928871b1a4205f490f80a5003210c44fe8c9b071a04d436640db814a0004035842f24a21c6c22d8431002e009c30882c3058a48cc06d837702b6024206dceab1dba3cac33f8f2881b33e643788ad280db0a6462e81e2803f007c052800b026e10f200fc01f0016029436080da803f0d6405080a5003e03643a182d4803f1f941ac811f07ba039c052813100160f0c1e580a10e761d0c17d812d0bae0f24051801f068201b200fc2c7052e007c18f80de823f0d6405082d481cf002c46483590e420d6405085bd034e0f740518c6480db028c03680e6823b10c4378410d94a205cc4fa40e5a7be2c4205bc29906dd023621a81310875012e1e3804b07824484122814d014e45fc0468125068602dc19984a9017f013404bd00715a502365808245029a012c0538013007e0f0404b81f92242028c00c813922423fdc2a181ad22fe028c00c818d068607a425580b720c61634207824b011a0b8434f4097a24245fc19983428097004c122814d22fe073c0518019031a0cec4a481af224204e485980e502324374884858d0de204ec17383c70796105c1dc8e85164a324400284191f123e0c7c28f871de21eb431a83f30d2a09543c1403f81460064122814d002645fc419804b014e00fc8598119067631ec19a9109099e0474564403f8096029c0518019048a053400983cb10660f1c1e0917f012e088c0bc81a102fe1e5c382834312a60ccc05b84e1072a0c4c65b8ac90a5a00fc4984097814600640098245029a04f202dc5770001012e0518019048a0534009883322fe468c0d7921d073a02f427781af073a028c00c8013048a0534419921d017a02fc198833b035605e4420856d0796073c0c685df00960a240268ad304321384204805b22e232dc16d405b809a06e402d86dd02560ffa02dce911d723c8ca8d85308097177404b810c802709140a6917f039e02742b681ab035e012c009805b02c20cc4029904d099e139c56485dd012f1a940d9886b0ba641a202dc09d0ada06bc12281ab0026012c42091a3002a05348bf81f90782052c02d840d079605640aa811f052a165404b8593293505568d192d502a905668d1902305c2100c62584431571055646e8b24829b028c00c82ec827b044c41940cd9fca04a41a3828481770b04344913f0b8a053409e805104c61a343b7875700161a249f386312396033400c9029196e1d6400081c3259202ea0a6c13d0582002c066826321660cec34491cb0d1a18c463e80e123fa1d5cad281650176070c000413d8cb20b040b483cb19c21a22095c28d1d7903ee07d91e2824b058c29b40b58c1e02d2090c2a50aa1047e10d835c80970cec025411986760fe208bc769047500ae01583148043007c010410da146082a07fc1ef060903ee6d6889e811b149c74d83b91d0a3ca45a58f3080db028c36083a8806703d4052841d2322463c21a9323022d005e0368a29002e28b45138125141e195c019800924c6566c8ea895d1026221405289e90c96043431c80ff13a61cbca7b85e9087a42ccaae4033811a00cc1688125141e289c00b8a2d00da28a491b91b12096203c4ae8cbb0fbe091c07a8119019a27a431c82fc811b00cc1688125141e0f3c513806d1452005c516875b0a7a14842a58a21011a116c329847b1fde45ac27991930dee12645058a23246e2054406883b1002067c1d984ed040a11a2046c017145a01b451480fb00da287c04688a112ba005c5168a270a4214f40198125141e28a43ad923727f6203c409872f1106221438a86790dba17a4515924722d60f04869408d848e04840928a0f144e005c516854b144248dc4098885101e220c29081c10a7a195c0368a290eb6238ca7f86790e5e1c5436e8a2b014a05ea019ca27002e28b4471812b0066091c046853d0a42152c0e08a2103f605b445d8118811b00cc123811f025604945078a2700da28a433d94c1143d00ce036895d023e04945078a271452005c516923707ee00cc0468a1e8233029408c412b80da28a400b8a2d01f6049432b8a0f00da28a40958a1f1996194ca7f412b819a0494507806d145245844fb89e90fc20f04505412593d2289c00b8a2d00da28a4092895d10e60f1c0044125a0c2049400b8a2d00da28a44f489f711360efc5054125849e0486513806d0ef232ea08fc017145a01b451480fb8c7227a2079c0f3023502368b089f6802f005c4f4806d14520f245078769144e195c046895d11420f2c004918d23be03443d18815040a06dc29e9269045e1eec51281d909324952046ca27002e28ac0368a290792283c3b483cb0012463440a88750a1a2884934808d199603ec6de863106122892046c0a5011a3614a069466811b029407a8d8520aa10748c8874b2132198427b86470869005e00b83c31415005e1e58009144e005c510854d00da28a447189e90f46257417780d6802f) (q (ReplayFast.packedGroup 6 0x42cc07d814b01fe2c5466040ff8002028c005826719f619c431c8e911ef23d0c0d4957e81f70294a3f80a300162b4407d8b1519f62b4c0dd8639035103ee00080a300162cd435d83ac81db0294a3f80a30016040c6d1804d06c203b4859834f27da273c31c812081bb029483c803102620a6406580dd0b6e039c02f8e0d01ef11ac71040e79cfa11ac76d405f8206017c06487851985037605281031e32389476f8e87025242f4a398fe4819702947bd8e331dde3d1c064c103036902fe19d80bf0fca0d0419a813101833a147948f39014a3c5c2e98e22817f02941a0833501773a1479c8f171c464c9479a40b3803e029412781770fc9027e2858000813b3ca479a8edd1e6e19c43d54059805602ca025c02b09223ff2002c059013a0914000800500160064306865d00ee10bc2a186cc800b001400580190096016605d80768097058c04a8058800b01dc04f80a7048a058c0c68b0111ca073c005807b0bd210bc8908001009600fc8bf90f5096214f42ad855710aa271449c931d1f8e3a1407e88db000a08fc49a893316da2f8c5eb8fff13b2039c8e4827b0b621aac2c340bb8c1e009a04fcb0124d1012e0b1804a80ff3c9472e82f51df901e6218807780561a22037c02b24690196325802b80560004005806305c2045408b402b80561974a1c82e10d1a1dbc201843280b3448409c402b8056018c00888eb00b20b8400580191f661fc49a59407017e004403785e513da3744872405980560b84031876f0ad60044475806f124a1a3499e80bf18622c7a015c2e100c60164216802b0ede15ac39281bf001642a40008927018100ae02c809f05c2002c00c806300ee01e406489210056019403f854880cb0b8403180bb059100ae02c809f001600ac0b780e08057018c17080c9124201dc02c809f014e10b40058019045e00ac108821501ba032c476874b09e21fbc12881d700ca137a06ec06305c20324490807900ff4cec2e280be80570164053806305c20324490842d045e01e404f806f001600649ae88470056097c03f402b9f6600aa064c079189601dc02c80a7085a01bc2148b8108ea1fbc064807f85320b843368063123e0b241a081c7024e055203ccc4b00ee016404f842d00de0b840318fb300f210a423a84431bbe03e42b3407980c6016415a80fb05c23ecc48f8cb700ee027c053800b003201e401588ed00fe197c1418ddd0b360b7c197852b079901fe20e8c4b085a01bc03183f11bbe20bc1298add00fe0cdc37d407f80c601fa03cc41d00c6016415a80fb05c23ecc48f8c4b196e01dc04f80a7085a01bc005801901ba0fc46ef882f2246094c03c84ad15ba07248da807f81fe049c03f860d1e5d037648f800b0032037441780f7005e04440a040f7804a03dc25682f11a3d0376986852500050166170800b0032018c21e940d01ba0564211842502b63ecc16780bb1bb60164179810b00560cd42a483c5040d056e03182e106bd0566a0682e100c60d7c06e80632226110c23a82231b3a3ecc91282ce82ab2f6476e8f350f563ca205fc2c9017d030680383d68167170c0318683018201aca33822d1fda10ac21680b2823b0e840aa811d035d055602b86f1086228cc03a415387421bc421892f7035d04de90381368297557c0a5833b1e6d04867bb8e311dda04847a2414d86862abc87181e882973ddc1568e30827b3aec7bd8f7707ea3a4a09bc265184a0b5a09ac5db03ca184a096d1f720be0bfa08fc0a5065103a6218833b014a03a400086f1022f401c42a40e99bb610c42e390b30676016412d86f1085a537c074410b80c64cec0df801081cf1afc2b988b522490396a9d8e7881bf3a9c0ca810080ff01fc50a40c98c4646e4a178442818301ac20e822c815f173c90040818322149c1a28747009a18b41a9840509c6206c3f6937b094501fe424885480c7007c03f40238e021bfc2fe90c88007000c0008aa100060004640865d00c6008c3078153200e2f22031cbc500460e7400b839f17f1000e040800b0002000c07280a11b0a423a001c08100162f1c58880af0012008c000801f0fca000c3848b95231a204c44280630caa0294a7b85e90876107484740818146020462f40af803e0294588824701e5020601180a5073e026425040239592032401180810146422c4ca8b95047e2f1409a876b04ea02bc4ec85e901cd02be1b6801b16d5020600b8027004603245648081172a0de40578bc5172a451c40a87a51c460cec70880c1132a01fc06f8e3102160bdc58840c18016007c06040df80fe2a8449e8c80815f2f148a388110f6e388c3b58017047a1b5c496870f079600241c5833b1c662dac70885b90d6605d4457819d148a1f440a380df05de09b45508d1d1329020656480c90fd21dcc096860b0536328c03f81c480470324564811f002e02044ca83ef01922b2408f8017010226540058bc700c601ec08b8813110a04dc0578023211e51fc24f80d6826f2b2408f8017010226540318301019201ec4f6947f09c9047e03d811e826b028c026860b025b2a84000411f81920e8440140e781920e8437840df8eda039c00040c98002037c06480e78016021c64040df80021d1455040c98002032439e8bc91542423c0518307002e10741b340c9845e002c0008c810e7648341c640c181ca38c2038c0c1019211e2033c6bb051e) (ReplayFast.packedGroup 6 0x4040806b200e16f4044904f1fda045410e811e80f301e4031886680f300ac03180790122004203cc063061e00c403186f100ca025c031822b009a225c04a816b22421654390871d1a96105438b81f6806300ac000806b0002000c015864b079601f407992ab0062018c06a843d0866107409280790a02033203cce61096a132406b8e691ca6068c09d404b80ee0126139860f0056004421780ce8043012c0438021009201e489090f5085e01da03cc08700f200ac49e80550719021e0108049035e02840438054814300ac49e838c810f008402491a3010e43d2010c0770042183c015893d01420ea405280550bb10296307802b127a008405083a9299e3194307802b127a10ac0508021075243d405a80f90cba102c0738327140a0422050c02b0ad10086301860f005624f432e8021004e183c09a8268810f10ac03b4049810e1dd43b787390cba00840248163079a055c0858167066e044c06e80ef0779012619e865d004200ac91a80490142021c3ba873b127a00043448603085604d424890f52872088c07c8d73118a040c05993232199028601592350cba0084134868b01e21a22024c0490151008e11f802280a7013c03e81f903e6139c03e81f9009e07cc2678002809f04c419d807d03f207cc0f7804f010610b4000807700d60444070404f809e01f40f780530196534c05082cb00c610ec6ce800122c2046a027c077009e02ec000404f80fa079c0f7804d0542013402980a50142032c05c8355016d006600c804e8017002c1c1412580160492096c00b2729049e00593ba81fb002c07e4121801607b208fc019041d031e00c80c68237002c0a14117801624e208ac01908b1044e00c89408223002c45b410b80323132084c0190a69040e00c815c81ff002c09740fb80164daa07bc00b190103d600588f481e7002c2f640ed80161f52073c0190d99038600c837e81bb00642bd40cd80160e3a065c00b0225032600588548187002c98e40c180323ed2035c00b00d502fe0058af48177002c78940b380162582052c00b18f9028e00c87b08143002c9cb409f8032487204ec01922010266005917c81270064382408f803241fa046c00b274d022e00c8fd08113006460f4081801648ca03ec00b01c101b60058964805f0064017405f8016262a02ec00b12d10166005820080a3002c4c9403380162662011c00b12e1007e005898e80330064005c00b048e00ca005c01f014a1b0400f80a300be014419e833b0752008c3f280a500b21c3c05083c324ae01741ab82bd00da002c2c885470962020410689ed0119002e0058c5d232e4284a95406d80b2007c051805f00a202841d487e500460cec387805d06ae0af405291f724ae0f0c19e91732646434c4c3952b232e020202ec01f067a0cc4052804d0d4a21ac098869703660b9402e405980da158c02c807c80db017c1e6800b00a21ddc00f80a307521f940528deb0e1a02f4a3f806d2806545c0ee406d80a2008c3f2801f014a002c3a587951b9601b4649407d803e0cf426784e700050166051801f00be014419d83a900461f9403180a50262557c3a3859127e6023c389813680a3007c3f2833b0dae008c052838b06620cf402881310c7e064421a8fcd0d4a06cc9c8886a80a3007c011838b009a3f343724033803e018c00080a500b1008e0058001014655dc01988f6803f017c02880a3002e008c00f88f3014a002c08d9489059e047c141807d01ea1c8c4688089160a066ca944089814a51fc02880a3002e007c58a8337226101f602f88f30c22027a02fc001014a093c1e4806500b351fc8fb80f304661832028c02311e60294028824f025901460518023003e23cc05280c31251007e011801f0132029447982cf003e16fc08d800100625224a3f80a3085649a427e921f0e861d2c1c8812d048e4c8c687862e803f007c479805100b20adc79488f30532029476e8f370192388a02ccf2911e60a646c18eaa80a302944798023059d013e20e804e806f042404880068063007c02c402d829201f2011c01f014a0cec1a08335006202ec00f808b014a046c01683c906820cd4018808900a20f2c0518103004642cc4e791750126013402f81208047007c04580a5023600b419d83c906820cd40508031078601441e5825b04e2008c01b4031814a046c19d9079006204c414c80b28113007c052811b005a0cec0458341066a0f0c04e907705320224018813101670304065805f1d263c946a18c8b1e89017e06580a50b6202cc7438e7d00be3832059c0a5020602cc7128edf019a3c62059c0cb0b620294073805f01ed0226052811b013a41dc19d80510e1e096c01b80891d0a3cd479b8f391c463c5c2d485a2811302841e483cb014a046c011c0010146002c01192170e9a0222011c0010146002c6ce88cb060e008c044409d814a046c19d83c90002028c2c585c104e2171c850952b166a027469888c4813b01345ec809c8047008c4e886ec811700b4052811b28fe0f2c028833b066a02848098361006245d423391130dc900b6052811b003e02cc19d80bf005a0294a3f81870756074c1a0833501ba47dc081825b01da03ec14c8271011603fc3688cb11ad1022e7498e311e4a3dec6a18129217a51cc04540ff87560004051800b0be21bc443c81ff1f6e19c431c8e91207e3de207dc0a528fe)))) (q (q (ReplayFast.packedGroup 6 0x1fc414c8de91ded0046008800d000e3bdc93584c7004e04046fe882111020cc401e8ea90ba60cf4753403d85ee2f7472e4027a4d6131c04d80270dde0a641ed93748023001c77b809b001a18e493584c7080e20743bf8011004e1bbc14c8c8d26e900b675482f71cb9001e003833b005a00460088016805b001c19d800d004e10c4216891d05324dd4000802d007a2304180804b05ee3abc0248e9e8097398c72c804984fa373201ec25d1cc900b6000802d05ee398c72c84a71b9900b60008e551d5e089c74f4007802e001c00a813306822dc40068009004249ac21881510c2204040cd86e10009007e09880228013000401883cb00fa00f400b800911ba0f0c0f84009879601f40048001007a003419d83c9003e0f0c1a0833503e201fc8bc830b1b02051c01680d2808b06bc0b3808e800b00140864043800a165a020c00505d500fe00280fe807b00140354039800a184a01ac0050eed00ce002806c805739b4031800d0b5200ac73886c3099600cc0748e5500820cc472e8129256a22b445790bb0fa2053c5bd818d123a0132019ce710d8639849c983311cb900ae7368e07005239540308e7080530cec0104023809e00860028001200e020200ec08d09cd00660028068801b006471880211e8a00342168f52801b006471880211e8a10c47bb8f7b0dba00742e680230962136c26c8f731eda1a5402d84eb00521454006841b10ad008e7bd80231ee6130c0014023803238c40108f4508623ddc2e68f7b0dba00ac75d801d00463cdc8f0803d01f639ba010cf7b00563aec02280191c62007426380331dda008479b83eb0d8a0a647bb85cf0425008600280331dda131c0158ebb008a00640108e308067131c002802b1d76007400c8e310c1200fc6f44021820a008200cc01900570d0400e4023867a007200cc01900f6169c00e4019803a006419e8f36803300647a28023096200ac9218eba805700647a28039004612c4200882111023dec00e85b70dc24ad419c8f24804700647a28003098e3dea00cc01d0b7e45247b9842b003a16fc13c8005000215dc7a9801d00ae3db425984eb004601ac00c8bce8047001460187b9211d0076011833b1d7600ac3c28f7b1e8a00747188e93273a00cc73780df201a20943da939d010a03442c74033804600cc7bb833b1d7600747188e9300563d147bd87a1053a3bb422b81950a46322c0e78f2524ae258a019ce9300563d140198ebb003a38c426481d080670cec011402b80460cec7bd8ebb003a38c4749802b00c23dda015ce93003a38c40ca800500563dcc74980231ef63b9c2df801d1c6200d45208eed0996327c36b815310f63db426a8a208057001474980231ef63b9c2df801d1c62134409f8a4100020a6477690ff00d60e2c0334023803a06bc7498e311e6e064c00b401d9d2600ac01380331eee00742168f530b9a010c79b802301d23aea021c02b1d26009c01982990ec204f200ece9300563d14264801c80670b1416184311e6e3aec0198f44805700140488e9300563d14264804300e6010c053833b01b1010e053802b031a3a4c0218015009a012419d8eba80933d1426487a91e4a41f42194043800a024479b8e9300563d1426480431eee0c5c8d483df0dc620847bd8881256a0cd4792403f81220c5a019c00505520082015c00508623ddc74980a7085a00040748f531d7617340118f37023a3dec09e86dd009a1184033897c8047010437191e0804302447bb401d9d26010c0138299003a3cdc7698ebb056a0b0c77681051eed0076013829907fa1d840394015800a0242005c42b01c50016002806f00160fac01080770862015404380008017002c03b4011867a037a005c011000a002c1698659021e008400085bf00de0cec04f802b0c1a030c46e810124d6525ca5794230756005400e808b00ea02c426c84b120d621ac701909d1d4d002e008842b0c160084037802b013e016400080050bd20cec1b587570e7a1dd43b7801f0c1a030c06483e311ba0404408880d101e0b443ec87f520da1f7c011911509fa49a407a88db007e004c5e7829d090e45140054023819200cc02888db23d202fa008c00500aa076c001400596020014025940724d1001603b80210022017c00f80010c1603243b280050046449440885e900de030c03d87d90562027402480fd11b600245dd80eb251e22e202fc06f0c16017a04fc0a1013e028403780ad02590286029801080bf045c000401180de0042019cbe30066031436a405180be2f54028409f800a01f204ecf29006e388a040c6f10101026604080210191007e00f8b9900022e4c01080ec812f00c404e9056812b014c0d7408981e60084306407982c6028a02cc02b140900fe17c82b1020e03f2009c3a106d600c4122816306760e241ce80790bf200845028001007e004c0918089086210ac098856d013e0f04055957306620164258832d07a5016670183cb0062073c02c84d50c1a030c56c8ea7020221ac3e582591b6501665888ac90406066402c40898002008402a80878c7e03da03cc079073a0cec048816318ba12a4043803f002600c4122856d013e00945a98b25078207e4174408782c610c421585bf23460004060806a80f309141c4816302464864034c06b0001008e04c824300460482018c03100d200ac03c902309ce13746b892ab00c6) (q (ReplayFast.packedGroup 4 0x11439e86e100e203240004009800a49ac46e8011000e002400584310b7e10ac00b83cd077608a401c800101c651f401f80c8802f004ca3d400b80420034002927100220634935833d06623a9c196802d260e04a401588ad00761eca004c035000f0014004803124d600340c6870f002e3a9c0038ef7191655fc01686e1066249ba003c031000a49ac46e8019000e1b740059374800f001c0048031000a005c753926b0e1e1b5c04b81532afe3bda00bc005001200c4935800d0e1e005c36b811d066e3bdc01684c70136154a00bc005001200c49358017004f05ac00184c7122a3bda00bc0050062003e935800d24e21b74003c099000100161a080291f7e0cec0d78009002e001419d8065001a1bc48038042800b00240328007002e046415b8fbf0676005c00283411d2a38347438e85001e39f200bc009002d00160048005002f01940084005802e001401d8145032e065419d87f10266027414c8fbf04ae401c79a80af1db9001601380110676397c0cb800d001239c4370880b0009009e00480648023001c00680091dee00445b880271caa00f40248ea7032e09ac068805d0c7200ca024c0271caa001c77b800d007a430c410888100222dc42d9926b0dc24ad419b8ea8807b001c01e8ef6804f00440038ef7004e00f6263926a804f) (ReplayFast.packedGroup 3 0x4c01780bd00124484018800d018e005405b89490081004e01280791f9100460298004801f001c072400b800a0254004c1270009001e1a08005003e18fc00e8002800b0014003806500222374935800900360e843789503004e06bc890814d2b460c62004c007001a010c0028011001249ac00686e1073249ba004c00b000a002477b809b24d6131c008818d001a001c00786e124de004c1e6833d06620eac753909d0059003e00280091dee026c93584c7001a16c4008818d000e1014412882111024ad40168629066e0f3475381cf01b5002e002800e8013002c2158431000a0044004824d24d623741cc941d16e2))) (q (ReplayFast.packedGroup 2 0x44009802f017a003c0038931242a0054387812b0dc255fa00ac00500620034003800b008e020c0088013005e02f490a85b30012064400784c9080a20743bf88250fa224c40499121254e005400b80a7001a16cc041800709de0c4448693131d7210bc6384017855605f41db4015800a002c02380830022) (q (ReplayFast.packedGroup 1 0xc258800725ba008a003c007000a000c2589009011a133a001c005011a00140938003003e139a003c00b002200dc00480050062003400580470106) (ReplayFast.packedGroup 0 0x8089000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35994 : (runProg 6 (evenMask 217) (s35994,get4 s35994 0) p35994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z730 15),Z4983,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5838,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,(R Z6712 u122 122),Z2684,Z2684⟩⟩,⟨⟨Z158,Z3774,Z158,Z158⟩,⟨Z943,(R Z5174 u112 112),Z943,Z943⟩,⟨Z2050,Z6072,Z2050,Z2050⟩,⟨Z2886,(R (R Z7068 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z349,Z4242,Z349,Z349⟩,⟨Z1129,(R Z5350 u86 86),Z1129,Z1129⟩,⟨(R u44 Z2243 44),(R (R Z6240 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3152 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4782,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),Z5650,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2514 49),Z6439,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z7645 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R (R Z5022 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),(R Z5859 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨Z978,(R (R Z5213 u38 38) u102 102),Z978,Z978⟩,⟨Z2116,Z6124,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z7181 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4502,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z5394 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,Z6319,Z2303,Z2303⟩,⟨(R u94 Z3218 94),(R (R Z7497 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z599,Z4876,Z599,Z599⟩,⟨(R u90 Z1436 90),Z5732,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z7758 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z5045,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2781,(R Z6828 u122 122),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1011,Z5265,Z1011,Z1011⟩,⟨(R u44 Z2147 44),Z6172,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),Z7228,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4637,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5456,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2351,(R (R Z6370 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4912 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5796 u38 38) u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2571 113),Z6580,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5084 u86 86) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z6016,Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R Z6949 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4078,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,Z5295,Z1064,Z1064⟩,⟨(R (R Z2185 u108 108) u122 122),Z6204,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u44 Z3087 44),(R (R Z7311 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z496,Z4745,Z496,Z496⟩,⟨Z1388,(R Z5604 u112 112),Z1388,Z1388⟩,⟨(R Z2397 u112 112),(R (R Z6394 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3269 63),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4936,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5812 u38 38) u102 102) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z735 15),Z4990,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1752 100),Z5842,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2689 100),Z6719,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3793,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z952,(R Z5195 u86 86),Z952,Z952⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6100 u122 122),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7086 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1154 u24 24),(R Z5366 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2249 44),Z6256,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4796 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1423 90),(R (R Z5678 u38 38) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2525 113),(R Z6446 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7651 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z754 79),(R (R Z5026 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5869 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z188,Z3843,Z188,Z188⟩,⟨Z985,Z5239,Z985,Z985⟩,⟨Z2131,Z6135,Z2131,Z2131⟩,⟨(R Z2961 u122 122),(R (R Z7202 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4542,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z5400 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z6344,Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z612,Z4883,Z612,Z612⟩,⟨Z1445,(R Z5743 u112 112),Z1445,Z1445⟩,⟨(R u49 Z2542 49),Z6547,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3405,(R Z7768 u122 122),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),Z5050,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R (R Z5976 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6872,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1018 u88 88),(R (R Z5278 u38 38) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3051 127),(R Z7237 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,(R Z4678 u112 112),Z472,Z472⟩,⟨Z1355,(R (R Z5478 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2358,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4919,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5800 u38 38) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z2593 u122 122),Z6590,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z887,(R (R Z5139 u38 38) u102 102),Z887,Z887⟩,⟨Z2002,Z6023,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z6953 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4100,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),Z5301,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z3115,(R (R Z7316 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z500,Z4750,Z500,Z500⟩,⟨Z1393,(R (R Z5617 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1644 94),(R (R Z5816 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2647,Z6659,Z2647,Z2647⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z5004,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5848 u112 112),Z1765,Z1765⟩,⟨(R u100 Z2693 100),(R (R Z6750 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z173,Z3799,Z173,Z173⟩,⟨Z965,(R Z5200 u86 86),Z965,Z965⟩,⟨Z2104,Z6108,Z2104,Z2104⟩,⟨Z2912,(R (R Z7092 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4334 u38 38) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1174,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1174,Z1174⟩,⟨(R u44 Z2258 44),Z6280,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3185,(R Z7416 u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u44 Z578 44),(R Z4855 u112 112),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1428,Z5699,Z1428,Z1428⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z7669 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u15 Z759 15),Z5030,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1860 100),Z5947,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2753,(R (R Z6804 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z996 u24 24),Z5245,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2136,Z6147,Z2136,Z2136⟩,⟨Z2986,(R (R Z7207 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4600 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5408 u86 86) u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2339,(R (R Z6352 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3239 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4890 u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1470 u30 30),Z5750,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),Z6558,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z7850 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z810 u112 112),Z5054,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1918 u102 102),Z5992,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6884,Z2806,Z2806⟩⟩,⟨⟨Z261,Z4006,Z261,Z261⟩,⟨Z1023,(R (R Z5282 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2155,Z6184,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z7289 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4704,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1367,Z5488,Z1367,Z1367⟩,⟨Z2367,(R (R Z6385 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4926,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5804 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z905 90),(R (R Z5159 u38 38) u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2024 u104 104),Z6036,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4154 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1082,Z5310,Z1082,Z1082⟩,⟨Z2229,Z6226,Z2229,Z2229⟩,⟨(R (R Z3121 u108 108) u122 122),Z7333,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4764 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1401,(R (R Z5623 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6414,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4948 u86 86) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5821,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),Z6666,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z5009,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R Z5853 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z178,Z3823,Z178,Z178⟩,⟨Z970,(R (R Z5204 u86 86) u112 112),Z970,Z970⟩,⟨Z2110,(R (R Z6116 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u49 Z2927 49),Z7116,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4458,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1180 u88 88),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z6294 u24 24) u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3202 u30 30),(R (R Z7491 u24 24) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u44 Z583 44),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u90 Z1432 90),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2533 113),Z6483,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z7685,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z5040,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5960,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2768,(R Z6822 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,(R (R Z5259 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u44 Z2140 44),Z6159,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2991 u26 26),(R (R Z7212 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4610 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1322 90),(R Z5415 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,(R (R Z6363 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4900 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),(R (R Z5791 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2550 49),Z6572,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5062,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5999,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,⟨Z1046,(R Z5288 u112 112),Z1046,Z1046⟩,⟨Z2171,Z6196,Z2171,Z2171⟩,⟨(R u44 Z3079 44),(R (R Z7293 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z489,(R Z4735 u86 86),Z489,Z489⟩,⟨Z1377,Z5591,Z1377,Z1377⟩,⟨Z2384,(R (R Z6389 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4931,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5808 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z6608,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z925,(R (R Z5163 u38 38) u102 102),Z925,Z925⟩,⟨Z2029,Z6052,Z2029,Z2029⟩,⟨(R Z2882 u24 24),(R (R Z7039 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4218 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5325 u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2237 u108 108),(R Z6232 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7363 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4777,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,(R Z5639 u112 112),Z1411,Z1411⟩,⟨Z2478,Z6426,Z2478,Z2478⟩,⟨Z3317,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z717 94),Z4958,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5833 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),(R Z6672 u122 122),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R Z4987 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5839 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),Z6713,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z162,Z3787,Z162,Z162⟩,⟨Z948,Z5175,Z948,Z948⟩,⟨(R (R Z2051 u36 36) u38 38),Z6079,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2896,(R (R Z7082 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z353,Z4243,Z353,Z353⟩,⟨Z1141,(R (R Z5359 u86 86) u112 112),Z1141,Z1141⟩,⟨(R u44 Z2245 44),Z6244,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3153 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4786 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),Z5652,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R (R Z5023 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),Z5860,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3831,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z979,Z5219,Z979,Z979⟩,⟨Z2119,Z6131,Z2119,Z2119⟩,⟨(R u113 Z2955 113),Z7186,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4522,Z406,Z406⟩,⟨(R Z1260 u26 26),(R Z5395 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2304,Z6328,Z2304,Z2304⟩,⟨(R u94 Z3219 94),(R (R Z7498 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z602,Z4877,Z602,Z602⟩,⟨Z1438,(R Z5734 u112 112),Z1438,Z1438⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7765 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z5046,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),Z5970,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2790,Z6846,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1012,Z5266,Z1012,Z1012⟩,⟨(R u44 Z2148 44),Z6174,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),(R Z7231 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4638,Z455,Z455⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5473 u38 38) u102 102),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2352,(R (R Z6372 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4914,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5797 u38 38) u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2573 113),Z6586,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z864,(R (R Z5093 u38 38) u102 102),Z864,Z864⟩,⟨Z1993,Z6018,Z1993,Z1993⟩,⟨(R u127 Z2847 127),(R (R Z6950 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4086 u38 38) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,Z5296,Z1065,Z1065⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6208 u104 104),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3091 44),(R (R Z7312 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4747 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6395 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z702,(R Z4937 u86 86),Z702,Z702⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5813 u38 38) u102 102) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),(R Z6628 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z737 15),(R (R Z4993 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1753 100),(R Z5843 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2690 100),Z6731,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3794,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z960,(R Z5196 u86 86),Z960,Z960⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7087 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4290 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1167,(R (R Z5369 u86 86) u112 112),Z1167,Z1167⟩,⟨(R u44 Z2252 44),Z6260,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,(R (R Z4804 u38 38) u102 102),Z562,Z562⟩,⟨(R u90 Z1424 90),Z5687,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2526 113),(R Z6448 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7653 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z755 79),(R (R Z5027 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1847 100),(R Z5870 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z986,Z5240,Z986,Z986⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨Z2966,(R (R Z7203 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z415 1),Z4546,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),(R Z5401 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,(R Z6346 u122 122),Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4885 u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1447,(R Z5747 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6548,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3408,(R Z7827 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z789 79),(R Z5051 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z5978,Z1911,Z1911⟩,⟨(R (R Z2803 u86 86) u102 102),Z6881,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨(R Z1019 u88 88),(R (R Z5279 u38 38) u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u44 Z2152 44),(R (R Z6179 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3056 127),Z7254,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,Z4682,Z481,Z481⟩,⟨Z1356,(R (R Z5479 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2360,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4920,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5801 u38 38) u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2594,Z6591,Z2594,Z2594⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z888 u26 26),(R Z5144 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2015,(R Z6026 u122 122),Z2015,Z2015⟩,⟨Z2855,(R (R Z6955 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),Z5304,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2191 44),Z6219,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7317 u24 24) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z501 90),Z4757,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1394,(R (R Z5618 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,(R Z4944 u86 86),Z708,Z708⟩,⟨(R Z1657 u88 88),Z5817,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z5005,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z5849 u112 112),Z1783,Z1783⟩,⟨Z2695,Z6752,Z2695,Z2695⟩⟩,⟨⟨(R u100 Z174 100),Z3800,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z966,(R Z5201 u86 86),Z966,Z966⟩,⟨Z2105,Z6112,Z2105,Z2105⟩,⟨(R u49 Z2914 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z4438,Z380,Z380⟩,⟨(R Z1176 u88 88),(R (R (R Z5384 u38 38) u86 86) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2261 44),Z6283,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3194,Z7424,Z3194,Z3194⟩⟩,⟨⟨Z579,(R (R Z4868 u38 38) u102 102),Z579,Z579⟩,⟨Z1429,(R (R Z5717 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2530 113),(R Z6468 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3365,(R Z7671 u104 104),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R Z5032 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5954,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2757,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z998,Z5246,Z998,Z998⟩,⟨(R u44 Z2137 44),Z6148,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2988 u26 26),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1317 90),(R (R Z5412 u86 86) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,(R (R Z6354 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3242 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z617 u108 108),Z4891,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1471 u30 30),Z5751,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),(R Z6566 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7852 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5056,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z5994,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4014 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1025,(R (R Z5283 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7290,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4710 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1369,(R Z5490 u112 112),Z1369,Z1369⟩,⟨(R Z2369 u38 38),(R (R Z6386 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3261 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z682,(R (R Z4928 u38 38) u102 102),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5805 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2619,(R Z6598 u122 122),Z2619,Z2619⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z913 u86 86),(R (R Z5160 u38 38) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2025 u104 104),Z6040,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2873,Z6972,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z334 79),(R Z4190 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1083,Z5311,Z1083,Z1083⟩,⟨Z2230,Z6227,Z2230,Z2230⟩,⟨(R Z3122 u108 108),(R Z7336 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z507,(R Z4768 u86 86),Z507,Z507⟩,⟨Z1402,Z5630,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6416,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4949 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5824 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6667,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z5010,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5855,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6772 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3826,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z972,(R Z5205 u86 86),Z972,Z972⟩,⟨Z2112,Z6119,Z2112,Z2112⟩,⟨(R u49 Z2930 49),Z7131,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4478 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1181,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1181,Z1181⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z6296 u24 24) u88 88),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R Z3203 u30 30),(R (R Z7492 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4873 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1433 90),(R (R Z5722 u38 38) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2534 113),Z6486,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z7687 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),Z5041,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5962,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),Z6823,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1005,Z5260,Z1005,Z1005⟩,⟨Z2144,Z6163,Z2144,Z2144⟩,⟨Z3018,(R (R Z7213 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4616 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5417 u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2347,(R (R Z6364 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4901,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2551 49),(R Z6576 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3456⟩⟩,⟨⟨⟨Z87,Z3727,Z87,Z87⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5064 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z6002 u104 104),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4054,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1048,Z5289,Z1048,Z1048⟩,⟨Z2180,Z6198,Z2180,Z2180⟩,⟨(R u44 Z3081 44),(R (R Z7307 u24 24) u88 88),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4740,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1381,(R (R Z5599 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2393,(R (R Z6390 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u63 Z3266 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4933 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5809 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z6616,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z926,(R (R Z5164 u38 38) u102 102),Z926,Z926⟩,⟨Z2038,Z6056,Z2038,Z2038⟩,⟨(R Z2883 u24 24),Z7051,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4226,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5341 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),Z6236,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7394 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4778,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1412,Z5645,Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z719,Z4959,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5834 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),(R Z6700 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4988,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),Z5840,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2687 100),Z6714,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3791,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z949,(R Z5179 u112 112),Z949,Z949⟩,⟨(R (R Z2052 u36 36) u38 38),Z6080,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2906 u104 104),(R (R Z7083 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z354,Z4246,Z354,Z354⟩,⟨(R Z1150 u24 24),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2246 44),Z6248,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),(R (R Z5673 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2518 49),Z6443,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7649,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R (R Z5024 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),Z5862,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3832,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z980,Z5236,Z980,Z980⟩,⟨Z2121,Z6132,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4526,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),(R Z5397 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,Z6339,Z2318,Z2318⟩,⟨(R u94 Z3223 94),(R (R Z7499 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z605,Z4881,Z605,Z605⟩,⟨Z1439,Z5736,Z1439,Z1439⟩,⟨(R u113 Z2540 113),Z6539,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7766,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R Z5047 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),(R (R Z5973 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2800 u102 102),Z6854,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1016,Z5267,Z1016,Z1016⟩,⟨(R u44 Z2149 44),Z6176,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),Z7234,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4646,Z459,Z459⟩,⟨Z1341,(R (R Z5474 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2354,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4916,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1536 94),(R (R (R Z5798 u38 38) u102 102) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2574 113),Z6587,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z877,Z5095,Z877,Z877⟩,⟨Z1999,Z6019,Z1999,Z1999⟩,⟨(R u127 Z2849 127),(R (R Z6951 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4088 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,(R Z5299 u112 112),Z1069,Z1069⟩,⟨(R Z2187 u122 122),Z6210,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3093,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z498,Z4748,Z498,Z498⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6396 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3271 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4939 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1629 u30 30),(R (R Z5814 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2636 113),(R Z6632 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z5000,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1754 100),Z5845,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2691,(R (R Z6734 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R Z167 u36 36),Z3795,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z961,(R Z5197 u86 86),Z961,Z961⟩,⟨Z2095,Z6104,Z2095,Z2095⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4298 u86 86) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1168,(R Z5371 u86 86),Z1168,Z1168⟩,⟨(R u44 Z2254 44),Z6264,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R (R Z4829 u38 38) u102 102),Z565,Z565⟩,⟨Z1426,(R Z5689 u112 112),Z1426,Z1426⟩,⟨(R u113 Z2527 113),Z6456,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z7658,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),(R (R Z5028 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1848 100),(R Z5871 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z990,(R Z5243 u112 112),Z990,Z990⟩,⟨Z2134,Z6140,Z2134,Z2134⟩,⟨Z2976,(R (R Z7205 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4594 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1274,(R (R Z5404 u86 86) u112 112),Z1274,Z1274⟩,⟨Z2328,(R Z6348 u122 122),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4886,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1464,(R Z5748 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R (R Z7829 u104 104) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z790 79),(R Z5052 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1912,Z5982,Z1912,Z1912⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6882 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,⟨(R Z1021 u88 88),(R (R Z5280 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2153,(R (R Z6180 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z7255,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4686,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1364,Z5481,Z1364,Z1364⟩,⟨Z2361,(R (R Z6378 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R Z4921 u86 86),Z669,Z669⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5802 u38 38) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2597 49),Z6594,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z889 u26 26),(R (R Z5157 u38 38) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2016,Z6032,Z2016,Z2016⟩,⟨Z2859,(R (R Z6956 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z4110,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),(R Z5307 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2197 44),Z6220,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3119 u122 122),(R (R Z7318 u24 24) u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z503,(R (R Z4759 u38 38) u102 102),Z503,Z503⟩,⟨Z1399,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6404,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4945 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5819 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6662,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z5006,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5850,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R Z6757 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z176 100),Z3813,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z967,(R Z5202 u86 86),Z967,Z967⟩,⟨Z2107,(R (R Z6114 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,Z4442,Z390,Z390⟩,⟨(R Z1177 u88 88),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6288,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R Z3199 u30 30),(R Z7433 u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4869 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1430,(R (R Z5718 u38 38) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,Z7676,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z5034,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5955,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2762,Z6816,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z999,(R (R Z5249 u38 38) u102 102),Z999,Z999⟩,⟨(R u44 Z2138 44),Z6155,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2989 u26 26),(R (R Z7209 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4607 u38 38) u102 102) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5413 u86 86) u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2343,(R (R Z6356 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3244 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4892,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1478 94),(R (R Z5789 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),(R Z6568 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5057 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z5996,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6903 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4018,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1031,(R (R Z5284 u38 38) u102 102),Z1031,Z1031⟩,⟨Z2167,Z6188,Z2167,Z2167⟩,⟨Z3068,(R Z7291 u122 122),Z3068,Z3068⟩⟩,⟨⟨Z486,(R Z4714 u112 112),Z486,Z486⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨Z2380,(R (R Z6387 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z684,Z4929,Z684,Z684⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6600 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,(R (R (R Z5161 u38 38) u102 102) u112 112),Z917,Z917⟩,⟨(R Z2027 u104 104),(R (R Z6046 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2876,Z6978,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z335 79),Z4206,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1086,(R Z5320 u86 86),Z1086,Z1086⟩,⟨Z2231,Z6228,Z2231,Z2231⟩,⟨(R (R Z3123 u108 108) u122 122),Z7339,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4775 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,(R Z5634 u112 112),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6420,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z715,(R Z4950 u86 86),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5825,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6668,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z5011,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),(R Z5857 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3827,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z973,(R Z5206 u86 86),Z973,Z973⟩,⟨Z2113,Z6120,Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z7159,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4482,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,(R Z5390 u86 86),Z1235,Z1235⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u94 Z3212 94),(R (R Z7493 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z586,(R (R Z4874 u38 38) u102 102),Z586,Z586⟩,⟨(R u90 Z1434 90),(R (R Z5723 u38 38) u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2535 113),(R Z6490 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7746,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R Z5043 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5963,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2776 u38 38),Z6825,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1006,Z5261,Z1006,Z1006⟩,⟨Z2145,Z6164,Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4630,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5436,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2348,(R (R Z6366 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4902,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5793 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2568 113),Z6578,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z5071,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1978,Z6007,Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4058 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1049,Z5292,Z1049,Z1049⟩,⟨(R (R Z2183 u108 108) u122 122),Z6200,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3085 44),(R (R Z7308 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z492,(R (R Z4742 u38 38) u102 102),Z492,Z492⟩,⟨Z1382,Z5600,Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6391 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3267 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4934,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6619,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3527⟩⟩,⟨⟨⟨Z147,Z3771,Z147,Z147⟩,⟨Z940,Z5170,Z940,Z940⟩,⟨Z2039,Z6068,Z2039,Z2039⟩,⟨(R Z2884 u24 24),(R (R Z7054 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z4230,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5345 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2240 u108 108),(R (R Z6237 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4780 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,(R Z5648 u112 112),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6436,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z7571 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),Z4980,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨Z2682,(R Z6706 u122 122),Z2682,Z2682⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z734 15),Z4989,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),Z5841,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,(R (R Z6717 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R Z164 u36 36),Z3792,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z951,(R Z5193 u86 86),Z951,Z951⟩,⟨(R (R Z2053 u36 36) u38 38),Z6095,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2907 u88 88),(R (R Z7085 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z366,Z4250,Z366,Z366⟩,⟨(R Z1153 u24 24),(R Z5365 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2248 44),Z6255,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4792 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7650,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R Z5864 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3842,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z984,(R (R Z5238 u38 38) u102 102),Z984,Z984⟩,⟨Z2130,Z6134,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z7194,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4538 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),(R (R Z5399 u86 86) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2321,Z6343,Z2321,Z2321⟩,⟨(R Z3224 u122 122),(R (R (R Z7500 u24 24) u88 88) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z608,Z4882,Z608,Z608⟩,⟨Z1440,(R Z5739 u112 112),Z1440,Z1440⟩,⟨Z2541,Z6540,Z2541,Z2541⟩,⟨Z3399,(R Z7767 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),Z5049,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6867 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1017 u88 88),(R (R Z5277 u38 38) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u44 Z2150 44),(R (R Z6177 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3050 127),Z7236,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,(R Z4658 u112 112),Z470,Z470⟩,⟨Z1343,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1343,Z1343⟩,⟨Z2355,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4917 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5799 u38 38) u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2577 113),Z6588,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z885 u26 26),(R (R Z5118 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R Z1070 u86 86),Z5300,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6211,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3106,(R (R Z7314 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z499 90),Z4749,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,Z5607,Z1392,Z1392⟩,⟨Z2401,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4941 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5815 u38 38) u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2645,(R (R Z6652 u104 104) u122 122),Z2645,Z2645⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),(R (R Z5003 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z5847 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2692 100),Z6746,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z172,Z3797,Z172,Z172⟩,⟨Z964,(R (R (R Z5199 u38 38) u86 86) u102 102),Z964,Z964⟩,⟨Z2096,Z6107,Z2096,Z2096⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7091 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4300 u86 86) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1171,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1171,Z1171⟩,⟨(R u44 Z2255 44),Z6272,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4850 u38 38) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1427,(R Z5694 u112 112),Z1427,Z1427⟩,⟨(R u113 Z2528 113),Z6458,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7667 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,Z5029,Z758,Z758⟩,⟨(R u100 Z1854 100),Z5918,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2750,(R (R Z6803 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z995 u24 24),Z5244,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2135,(R Z6144 u104 104),Z2135,Z2135⟩,⟨Z2977,(R (R Z7206 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z429,(R (R Z4596 u38 38) u102 102),Z429,Z429⟩,⟨Z1287,(R Z5406 u86 86),Z1287,Z1287⟩,⟨Z2338,(R (R Z6350 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4887,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1465,(R Z5749 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z6556,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R Z7839 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R Z5053 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,Z5984,Z1913,Z1913⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6883 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z250,(R Z3986 u86 86),Z250,Z250⟩,⟨(R Z1022 u88 88),(R (R (R Z5281 u38 38) u102 102) u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2154,Z6182,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z7256 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4698,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨Z2364,(R (R Z6380 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4924,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6595,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z904 90),(R (R Z5158 u38 38) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2022,Z6035,Z2022,Z2022⟩,⟨Z2862,(R (R Z6957 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z328 79),Z4114,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1075,(R Z5308 u112 112),Z1075,Z1075⟩,⟨Z2215,Z6222,Z2215,Z2215⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R (R Z7319 u24 24) u88 88) u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z504 90),Z4761,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1400,(R (R Z5622 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4946 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5820,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),Z6663,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z5008 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5852,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),Z6762,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3814,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z969,(R Z5203 u86 86),Z969,Z969⟩,⟨Z2108,(R (R Z6115 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z7111 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4454 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6292 u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3201 u30 30),(R (R Z7489 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4870 u38 38) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1431 90),(R (R Z5720 u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2532 113),Z6482,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z7677 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z5039,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5959,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2764,Z6819,Z2764,Z2764⟩⟩,⟨⟨Z218,Z3866,Z218,Z218⟩,⟨Z1000,Z5255,Z1000,Z1000⟩,⟨(R u44 Z2139 44),Z6156,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2990 u26 26),(R (R Z7211 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5414 u86 86) u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2344,(R (R Z6362 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4899 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1480 94),(R (R Z5790 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2549 49),Z6571,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5060,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z5998,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6905,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,(R Z4034 u112 112),Z275,Z275⟩,⟨Z1032,Z5285,Z1032,Z1032⟩,⟨Z2169,Z6194,Z2169,Z2169⟩,⟨Z3071,(R Z7292 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z488 90),Z4733,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨Z2381,(R (R Z6388 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3264,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4930,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6604 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z922,(R (R Z5162 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2028 u104 104),(R (R Z6048 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6981 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4210,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1095,(R (R Z5323 u86 86) u112 112),Z1095,Z1095⟩,⟨(R Z2236 u108 108),(R Z6230 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z7341,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4776,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,Z5636,Z1404,Z1404⟩,⟨(R u44 Z2465 44),(R Z6424 u104 104),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R Z3316 u112 112),(R (R Z7564 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4957 u38 38) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z6670 u122 122),Z2678,Z2678⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R (R Z5021 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),(R Z5858 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2731 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3829,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z974,(R Z5207 u86 86),Z974,Z974⟩,⟨Z2115,Z6123,Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4498 u112 112),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R (R Z5393 u86 86) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,Z6300,Z2300,Z2300⟩,⟨(R u94 Z3213 94),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z593,(R (R Z4875 u38 38) u102 102),Z593,Z593⟩,⟨(R u90 Z1435 90),Z5730,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2536 113),(R Z6492 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z7755,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),Z5044,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5964,Z1871,Z1871⟩,⟨(R Z2778 u38 38),Z6827,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1010,(R Z5264 u112 112),Z1010,Z1010⟩,⟨Z2146,(R Z6168 u122 122),Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z7225,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4634 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1328 90),Z5447,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2349,(R (R Z6368 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4910,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5794 u38 38) u102 102),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2570 113),Z6579,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1980,Z6015,Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4060 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,(R Z5294 u112 112),Z1063,Z1063⟩,⟨(R Z2184 u108 108),Z6203,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,(R (R Z7310 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z495 90),Z4743,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1383,Z5601,Z1383,Z1383⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6392 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4935,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1606,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6622,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3528⟩⟩,⟨⟨⟨Z155,Z3773,Z155,Z155⟩,⟨Z941,Z5172,Z941,Z941⟩,⟨Z2040,Z6071,Z2040,Z2040⟩,⟨(R Z2885 u24 24),Z7058,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4238 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5348 u86 86) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2241,(R (R Z6238 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4781,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1414,(R Z5649 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2513 49),Z6438,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3320,Z7576,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4982 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5836,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2683 100),(R Z6710 u122 122),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35994 ok35994)
