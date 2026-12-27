import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7748398199865981878284) (lf 57349)) (node (lf 990879889489084564) (lf 136352529088632) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516143) (lf 136347495825448) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 122605478903828) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 891794094777925652) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 83567984312344) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 9150449851752004452406) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266891) (lf 122606955495466) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956877) (lf 3539327) (lf 909835981346619428) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 9150566928849641881624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8043744296414825070664) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 990900776048754758) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 963877534721294388) (lf 1044932977064869938) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 8265123215508996046876) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 136347764326512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 7231889363602151653384) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204359) (lf 3408183) (lf 945832893065166860) (lf 1204359)) (node (lf 1564833) (lf 7379508356586416799760) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 1008901981559586862) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 81370236518420) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3318163) (lf 801731996492808228) (lf 5033271307)) (node (lf 57728185999369) (lf 810731503327019032) (lf 57728185999369) (lf 57728185999369)) (node (lf 50032947060747) (lf 1116992771468492854) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 878300893584719896) (lf 765703200144965670) (lf 10134659219)) (node (lf 64325524299827) (lf 85769423487004) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443400341) (lf 981897974504865868) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950812216) (lf 1044950569250971730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094462613) (lf 107214866874426) (lf 8117477220718175928376) (lf 101715094462613)) (node (lf 106115288719513) (lf 1008905279020367912) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057755) (lf 801715506838388744) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248821441) (lf 74772696760328) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 909804096448970764) (lf 4630683653)) (node (lf 4362346521) (lf 1008885487811264528) (lf 4362346521) (lf 4362346521)) (node (lf 15369543813) (lf 864790092018352180) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 122608700391460) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3244397) (lf 97860561813540) (lf 42333143965709)) (node (lf 352293) (lf 7379562404179991855128) (lf 352293) (lf 352293)) (node (lf 51132458688581) (lf 1116994970491748410) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 107758515421244) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 1116982327987077144) (lf 990883183661121574) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 837755297698627612) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 123153624596556) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 7305541231908302716936) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 117660831105100) (lf 1044943972181000252) (lf 10537361555)) (node (lf 102816351084699) (lf 900825483422728232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 990866691188293640) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 8560280116893024223240) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 81369766330388) (lf 11208302727)) (node (lf 319523) (lf 1116971880479064080) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 927840486801653812) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 1004396186532397094) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956875) (lf 3449251) (lf 1044936275599491108) (lf 9731956875)) (node (lf 16040452263) (lf 981868287690899480) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 8265105220901695832128) (lf 16040714443) (lf 16040714443)) (node (lf 13724936103172250566708) (lf 909834883244310596) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147990677) (lf 107212853706780) (lf 1044928579018129450) (lf 12147990677)) (node (lf 135802102669479) (lf 900805694897848348) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 9150566962934502342742) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056863) (lf 882780298319003656) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 1008923977362178134) (lf 8117477227315245695044) (lf 51131384569877)) (node (lf 4094124061) (lf 123151745384488) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450662432) (lf 122604942229516) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3375389) (lf 909804095509135372) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3457321) (lf 7231925394598193938444) (lf 90119)) (node (lf 270363) (lf 8043465042451602014224) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 810743595539005486) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1004400583371014164) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3293529) (lf 990873288056471572) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 1116976278524985368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 981884780365316150) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 122606955724842) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 1098987168514752548) (lf 10805715085)) (node (lf 133603213615283) (lf 1008889887736987672) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512451469747699730) (lf 963880279742267464) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 945866978798223434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233365) (lf 900827140072210486) (lf 882806686598266936) (lf 48930482233365)) (node (lf 35737953542169) (lf 1008892085954936860) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 122609640030271) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 7231925392399170682888) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1098955282677465100) (lf 1597579)) (node (lf 1564827) (lf 810727105280507920) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 7379517383576880857140) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1044916484390510612) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3473761) (lf 909818389160312868) (lf 10403029131)) (node (lf 3959808043) (lf 819738700165857304) (lf 3959808043) (lf 3959808043)) (node (lf 99739700883462732043010058) (lf 864793390553235514) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 1004410481391730744) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 900803493189935128) (lf 7231925408891845099558) (lf 12013723795)) (node (lf 33538930286629) (lf 7084360458003596869660) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443285653) (lf 113258019799116) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 122610311200856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094446217) (lf 107215269527616) (lf 8560280143281303289912) (lf 101715094446217)) (node (lf 136902151184565) (lf 900819985864507432) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605853) (lf 74773166522376) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1044912086343942156) (lf 13221568645)) (node (lf 6510092321) (lf 7896134284241535614992) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 8265042163909842763828) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 122609103093796) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3457393) (lf 945853783786012708) (lf 86321394720901)) (node (lf 4093943821) (lf 9150449835259330035736) (lf 4093943821) (lf 4093943821)) (node (lf 51132458688525) (lf 9150485886046581620800) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 122609103093820) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876947) (lf 878297595318222876) (lf 9002893904764476096550) (lf 10268876947)) (node (lf 101167217918100) (lf 837755300919853084) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116164759) (lf 8043744299713359953998) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 8559919828922833928200) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 136347495530531) (lf 1098989367538040892) (lf 12550627475)) (node (lf 855786745484361882) (lf 105560632983592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778331) (lf 666609717040283660) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 666609714691473420) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 747678906030800916) (lf 11208417415)) (node (lf 1400995) (lf 7084252369413516525592) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 963869283820683316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 882796792805621798) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745222795) (lf 3219847) (lf 111055640952868) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 83571205832728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714383) (lf 105561438683200) (lf 16040714383) (lf 16040714383)) (node (lf 16712114357) (lf 107758515585092) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691192343) (lf 13087244328) (lf 882803388063383602) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 981870486714155036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 1008923972597448790) (lf 66526426767385) (lf 66526426767385)) (node (lf 909375) (lf 990866690986508296) (lf 909375) (lf 909375))) (node (node (lf 85837127663781805736280084) (lf 117660831416406) (lf 8560280149878373056580) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 963883575726948392) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 1004411577950584844) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 1044912086343516172) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 7748461250260765179916) (lf 286739)) (node (lf 221199) (lf 6641530507245635469328) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 819750797209681966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 882786897200971796) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3440987) (lf 8117450179329202356244) (lf 110511187370117)) (node (lf 22542605918217) (lf 6715425574329711493144) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 8265069186607118663734) (lf 13490512009) (lf 13490512009)) (node (lf 8389533803) (lf 1004410480989077554) (lf 8389533803) (lf 8389533803))) (node (node (lf 1319057) (lf 963877532305375248) (lf 115454627168292) (lf 1319057)) (node (lf 8929061900174174208146) (lf 810733698323644444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430134419) (lf 981894678251782216) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122649) (lf 990902975072010314) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48930482233353) (lf 107214598438966) (lf 101160975827000) (lf 48930482233353)) (node (lf 66524279119897) (lf 85770229383196) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 1004379691844468744) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 7231952413996934955016) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3522875) (lf 882782498684698636) (lf 872488965)) (node (lf 1826967) (lf 9150404794865009737744) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 819754095744565300) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 122606955348004) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3162467) (lf 1098969576328445988) (lf 13624270987)) (node (lf 129205167022219) (lf 9150404799263056248856) (lf 129205167022219) (lf 129205167022219)) (node (lf 129207314800843) (lf 1116994970222952506) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 1004413779926663224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161436819) (lf 107212584878104) (lf 7453313359374526644262) (lf 14161436819)) (node (lf 64325255864357) (lf 8043591149838238384156) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154513055892) (lf 1117010363385823308) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956283577) (lf 1099000919389798492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302635278484) (lf 963880284506996808) (lf 945863679390810172) (lf 828750302635278484)) (node (lf 1116998273120780468) (lf 100063074762792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718491165) (lf 891787499385962504) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 765693303332306964) (lf 882786900221427845)) (node (lf 15100813469) (lf 963849492611383312) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 963869282075770932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 14965997604) (lf 15503777959) (lf 15503777959))) (node (node (lf 85771571798154) (lf 3178869) (lf 1098976173398310948) (lf 85771571798154)) (node (lf 1351112876378849292) (lf 7896107267041817853976) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 5167947789) (lf 981890277923455040) (lf 5167947789) (lf 5167947789)) (node (lf 16309182643) (lf 120952655151164) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 9003056034351061729318) (lf 86321931657349)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 963883578277150798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 7453151213295266594824) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 1044956066809086012) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 963880277192015912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 747674510333100044) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 8559955859918876213260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3539279) (lf 7748434233061047418900) (lf 1122313)) (node (lf 1368103) (lf 8264843990133075312664) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1008905280094470196) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 945847187588923430) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13892968591) (lf 3441021) (lf 127550328635428) (lf 13892968591)) (node (lf 12886327440) (lf 9150512885654113337368) (lf 12886327440) (lf 12886327440)) (node (lf 15101190289) (lf 981894675969966152) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 1044942872669577284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 963877534318641198) (lf 1044932977064640562) (lf 10268893319)) (node (lf 1515577) (lf 85770229088284) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1008926170815397978) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105583) (lf 6789149491433807593480) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 119859854671962) (lf 990907372917162066) (lf 121506572230805)) (node (lf 68723839311901) (lf 1117010363385823272) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 6789149493632830849036) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 9002839847275296391180) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 810727101253877776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 927837185985052718) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 909808494965243924) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3178845) (lf 1098959680724205588) (lf 900799099506311300)) (node (lf 57727112241161) (lf 7600869289869380583448) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 981884781841825846) (lf 15638012041) (lf 15638012041)) (node (lf 925773) (lf 97862910935090) (lf 925773) (lf 925773))) (node (node (lf 5570224147) (lf 1116999919636250640) (lf 134148203937828) (lf 5570224147)) (node (lf 31339638579237) (lf 85767007567900) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482323) (lf 1117002666804641864) (lf 16443482323) (lf 16443482323)) (node (lf 70926621024345) (lf 115455096979538) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252200188107210772) (lf 107214866579514) (lf 7453367412465659838520) (lf 84628054252200188107210772)) (node (lf 66524279021593) (lf 864790088797028392) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 122604673597448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 882780298319200264) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 7453376395475658784780) (lf 1409392645)) (node (lf 2214830097) (lf 8043681215233716191248) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 7379562419573154644020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 101161445556260) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 93464394285092) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 8264979098121896673304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981897982089117834) (lf 981886980865081402) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896979) (lf 122607895248952) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004497941) (lf 981891931351760920) (lf 8560118003799113007142) (lf 29139004497941)) (node (lf 64325524299797) (lf 819740901605031964) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254355) (lf 1117012562409111628) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284664) (lf 6272523563778688778248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1117002669690388552) (lf 1098986069003108412) (lf 1269787)) (node (lf 1116998273120764056) (lf 102259682132008) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12839492372788972978204) (lf 945830694914506760) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3260681) (lf 945830694444744712) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 882786895388770324) (lf 2617368583)) (node (lf 12953329809) (lf 981863891926204432) (lf 12953329809) (lf 12953329809)) (node (lf 127007486189767) (lf 1116991671688069172) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 127550328922148) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301739535) (lf 3342709) (lf 909828284765110308) (lf 5301739535)) (node (lf 11745452199) (lf 9150485864056349065240) (lf 11745452199) (lf 11745452199)) (node (lf 43435743043599) (lf 105561438388288) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 134148203995196) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876933) (lf 981891931620196380) (lf 8560118005998136262698) (lf 10268876933)) (node (lf 101717107957927) (lf 7600959364060951412764) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1117005965339525198) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329235005) (lf 765686706262540296) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025421) (lf 1117005970372755534) (lf 891820484265033796) (lf 33537051025421)) (node (lf 68723839311931) (lf 109959484866600) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313305) (lf 1004400582834143244) (lf 70925010313305) (lf 70925010313305)) (node (lf 3408153) (lf 828739301008506892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 828743699323617300) (lf 40133852274697)) (node (lf 56627600613383) (lf 810731499300388888) (lf 56627600613383) (lf 56627600613383)) (node (lf 48933166964745) (lf 1116991671956865076) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 990883183862710310) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 945863679390810148) (lf 1224988445433233416)) (node (lf 32439284441139) (lf 9150548914451132366872) (lf 32439284441139) (lf 32439284441139)) (node (lf 13826064528) (lf 109959484899400) (lf 13826064528) (lf 13826064528)) (node (lf 16712130791) (lf 945864779774967878) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 107214061666350) (lf 9002920932959310135346) (lf 14429642899)) (node (lf 66524279136309) (lf 8265105201110486532124) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 1117012562677792858) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682637) (lf 1117015865977405536) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107741) (lf 119855089664040) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1004423672578670604) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 6789167508031340363788) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 765688908372852748) (lf 90117)) (node (lf 990879889489084556) (lf 684626310882066448) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581247) (lf 8322416680) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 747678908379611156) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 909808493555843092) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 963853888912687128) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 7896107283534492270646) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 882798991828877354) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187983) (lf 878285499884830736) (lf 945864778902454308) (lf 1187983)) (node (lf 102816619602099) (lf 981868289972715544) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 8265105225299742343240) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1004423676470984774) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 8560280139982768406578) (lf 1253401)) (node (lf 66524279136297) (lf 981870488190664732) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 122604673818632) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 765686709349597192) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3424567) (lf 76971720015884) (lf 1597575)) (node (lf 1826977) (lf 810727102864588816) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 1116988373153480750) (lf 581699) (lf 581699)) (node (lf 958565) (lf 122605479329812) (lf 958565) (lf 958565))) (node (node (lf 2885804043) (lf 3375457) (lf 828753594659684388) (lf 2885804043)) (node (lf 10920940896786378440740) (lf 810731504132325400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 58829979639883) (lf 7379562422871689527354) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 101161445589048) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 878301993096364056) (lf 8560054953404329705510) (lf 10403094675)) (node (lf 29140480991253) (lf 1116978477548240924) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482309) (lf 1008919572671742028) (lf 16443482309) (lf 16443482309)) (node (lf 113643491687329514818043960) (lf 1098993765584617535) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462601) (lf 1116999922454822970) (lf 8560235107285029503032) (lf 101715094462601)) (node (lf 136902151184567) (lf 98963563118632) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 1004400582565707784) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303889002688) (lf 990866690986704904) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8117477196528920117260) (lf 4630814725)) (node (lf 6509830169) (lf 79172354015248) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 864790092823658548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 108858027065380) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167521805) (lf 3285391) (lf 882803388063301668) (lf 5167521805)) (node (lf 4093992973) (lf 864774696439644184) (lf 4093992973) (lf 4093992973)) (node (lf 5167996997) (lf 900825483691229248) (lf 5167996997) (lf 5167996997)) (node (lf 16846332147) (lf 122608700391484) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931263069331460) (lf 1116999920173121560) (lf 1044926379994873894) (lf 10182836931263069331460)) (node (lf 134702591025331) (lf 8264979100320919928860) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 136347495825484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 7453115184498247565320) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 119859854393420) (lf 945866977925742652) (lf 10537361547)) (node (lf 138001260109995) (lf 105558217064488) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135155868) (lf 1004423672310235144) (lf 123160135155868) (lf 123160135155868)) (node (lf 3440913) (lf 9003056017858387312648) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 1044916484390027284) (lf 13355786375)) (node (lf 352291) (lf 79173159616528) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 927840487606960180) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 1004400584578973734) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956871) (lf 3473785) (lf 1098979471933243428) (lf 9731956871)) (node (lf 16040452239) (lf 1008889885857775640) (lf 16040452239) (lf 16040452239)) (node (lf 13893197967) (lf 963875880890449984) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 1004413780731969604) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147925125) (lf 109964249595944) (lf 828760191998033970) (lf 12147925125)) (node (lf 100617327796375) (lf 9150485866255372320796) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 981902374833176662) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007727) (lf 891787497707962376) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 117660831318102) (lf 9002920942854914785348) (lf 51131384569869)) (node (lf 8389107771) (lf 7516815400) (lf 8389107771) (lf 8389107771)) (node (lf 17248821469) (lf 882782499154460684) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 945832893064970252) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3506477) (lf 828739301277106188) (lf 155655)) (node (lf 270351) (lf 684626315713904656) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 7896017207143898185774) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 828743701672427540) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3342681) (lf 1044916484390223892) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 83571205537816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1008906378532192310) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 1004403883919212594) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715085) (lf 107212048007184) (lf 945866977925742628) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 1116976278525575192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 8265123239698251857992) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 1004418179181199434) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 107214598144054) (lf 891813885987225656) (lf 31337759285257)) (node (lf 66524816023605) (lf 9150593952646429409308) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 14965997631) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 8117369107938839773192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7305793435686459179020) (lf 1597587)) (node (lf 1826971) (lf 810727106085814288) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 819754093328646196) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1099000914557960212) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3490145) (lf 91265370996772) (lf 11476770955)) (node (lf 102816082649227) (lf 7896026202248525037592) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 891813887665029176) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 900809545872900120) (lf 7453286337776762372134) (lf 14161207443)) (node (lf 33538930286613) (lf 810733699934355484) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155184259268) (lf 981902372551442508) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905775554745) (lf 127550328922200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715631349897) (lf 1116999922857476160) (lf 9003056044246666379320) (lf 101715631349897)) (node (lf 136901614280857) (lf 100060658843688) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057741) (lf 122604673794056) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260675) (lf 7453367386077380771848) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8560280119092047478796) (lf 10000375941)) (node (lf 10805813401) (lf 8043708236831480463376) (lf 10805813401) (lf 10805813401)) (node (lf 47834057990151) (lf 900818889037381684) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 115455096930340) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3482023) (lf 97862440861732) (lf 702640716170477700)) (node (lf 499749) (lf 864774699660869656) (lf 499749) (lf 499749)) (node (lf 5167996941) (lf 900825486912454720) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 115455096930364) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 878300893853155356) (lf 990883183661350950) (lf 99516339626131)) (node (lf 134152768102578) (lf 7379562406379015110684) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116066455) (lf 8265105228598277226574) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 666607514057605128) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 136352529055820) (lf 120952453791804) (lf 14698111123)) (node (lf 1126004372998078634) (lf 1116998268757737512) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778327) (lf 1004384090159480844) (lf 778327) (lf 778327)) (node (lf 3391763) (lf 7231790286609372577804) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 765693304540315668) (lf 13355901063)) (node (lf 1466531) (lf 702645109854011416) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 963869284625989684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1004410480183771174) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892706443) (lf 3375485) (lf 115454224334884) (lf 13892706443)) (node (lf 12953444497) (lf 7896134288639582126104) (lf 12953444497) (lf 12953444497)) (node (lf 8781650092016033906830) (lf 1116998269026631744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 122608700555332) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 900827139535339566) (lf 909824986230259762) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 1008892084881031196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 1117010363386036310) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 115457138689183988937637950) (lf 1044909887320260616) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 1008926176385433690) (lf 1044943972181147718) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 1008919572671741992) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 909804096918732812) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 1098955282677268492) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 828739303156154380) (lf 77978150488493595035746308)) (node (lf 188431) (lf 7084252365015470014480) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 837765193303277614) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3473755) (lf 8117477200926966628372) (lf 110511187435657)) (node (lf 57727112241189) (lf 7084360455804573614104) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 927841586313281590) (lf 128106595147913) (lf 128106595147913)) (node (lf 925803) (lf 1004411580500721714) (lf 925803) (lf 925803))) (node (node (lf 1204243) (lf 1008885487810928656) (lf 1044950569250865188) (lf 1204243)) (node (lf 8929061901273685835922) (lf 837755296490520604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309248211) (lf 1008916275210747976) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077785) (lf 1004423676739420234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 1116999922186387510) (lf 990893079265771576) (lf 48932092846089)) (node (lf 35737953443865) (lf 1116978477817331740) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 828737104132898824) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8117450174931155845132) (lf 1409359877)) (node (lf 1826959) (lf 864770298393133072) (lf 1826959) (lf 1826959)) (node (lf 11953940561512800755778) (lf 819754096549871668) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 97862910623780) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476885643) (lf 3195235) (lf 828755793682972708) (lf 11476885643)) (node (lf 837765199679471754) (lf 819738703387082776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416439435) (lf 102262903504954) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 1004418177973239864) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 927848735823216664) (lf 7748461264554416341030) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 8264952078723155656732) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184144532) (lf 117656066375756) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641238713) (lf 5460866824533992112136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828746454143238280) (lf 981894683016511560) (lf 107758045659196) (lf 828746454143238280)) (node (lf 9150449853405433594008) (lf 1116992771199516712) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12839492374438441861196) (lf 1004411577682149384) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3350935) (lf 9002893888271801679880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3227975) (lf 801722100888141844) (lf 1105927)) (node (lf 10805780625) (lf 9150548910053085855760) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821732469624815622) (lf 981883680853688372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 120952655151140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771370446980) (lf 3195253) (lf 101159096746020) (lf 85771370446980)) (node (lf 1433647) (lf 8043681219631762702360) (lf 1433647) (lf 1433647)) (node (lf 6241755149) (lf 1008911876090331200) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 122610311200828) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 107212853313564) (lf 828755793951522858) (lf 99516339658901)) (node (lf 31339772796967) (lf 864776897878818844) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 8265123242996786741326) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1130536563082215610) (lf 8559955857719852957704) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 1098999263142838332) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 1008916274136809512) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 747674506507878412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666164743) (lf 3162451) (lf 801722103438393364) (lf 22541666164743)) (node (lf 30239724216359) (lf 9150287705672744402968) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1008905280899776564) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 1004418176765280294) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 134148203708452) (lf 7600842263877932630150)) (node (lf 12886327440) (lf 8043744270026546003992) (lf 12886327440) (lf 12886327440)) (node (lf 15101141137) (lf 1008916274136842312) (lf 15101141137) (lf 15101141137)) (node (lf 8121147447) (lf 1099000917779185732) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 981891932828155950) (lf 1098976173398392882) (lf 12282175639)) (node (lf 35737953558581) (lf 8043708243428550230044) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987383320) (lf 9150593986731289870426) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105567) (lf 747672308961034248) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 123158389456992) (lf 1044956066809086040) (lf 121506572230797)) (node (lf 4094074909) (lf 117656066375720) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 76972190007308) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 747674507984289804) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 882782497342455820) (lf 1335429)) (node (lf 1319067) (lf 819734300642836496) (lf 1319067) (lf 1319067)) (node (lf 17248559265) (lf 1008901980485681198) (lf 17248559265) (lf 17248559265)) (node (lf 860261) (lf 1004413777510744084) (lf 860261) (lf 860261))) (node (node (lf 900803497552822404) (lf 3244381) (lf 8560280123490093989908) (lf 900803497552822404)) (node (lf 31338833158153) (lf 7896017195049270280216) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044945627757707400) (lf 9150566945342316298294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1024077) (lf 122607492595762) (lf 1024077) (lf 1024077))) (node (node (lf 5570256915) (lf 107212048400400) (lf 1044956066809085988) (lf 5570256915)) (node (lf 64325255864371) (lf 963856087935942684) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832787605) (lf 109959485194312) (lf 14832787605) (lf 14832787605)) (node (lf 66527500640313) (lf 122609640079442) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210760) (lf 963877535123947578) (lf 8117450199120411656248) (lf 84628054252200188107210760)) (node (lf 106115288719541) (lf 900818886352863272) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 747672311309844488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 891787497708158984) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 891789697939456012) (lf 2483134469)) (node (lf 4362346525) (lf 8265042144118633463824) (lf 4362346525) (lf 4362346525)) (node (lf 11953940561512599404548) (lf 864790089602433076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 122607894986788) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3211625) (lf 990885382684229668) (lf 1155085)) (node (lf 8633913991695749628042) (lf 837753101091291160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 9150566947541339553850) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332435) (lf 1004423675531460664) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182728842672787832836) (lf 1008895936929988632) (lf 9002839861568947552294) (lf 10182728842672787832836)) (node (lf 64324987297813) (lf 819740902410338332) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 119855089664076) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121531563521933496) (lf 6789032397843495747592) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 909835981346619452) (lf 3959660571)) (node (lf 1531963) (lf 1008908577555300392) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1004418174752014344) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 990866690986934280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 891794094777729044) (lf 4765048839)) (node (lf 15100813457) (lf 1008885488885170192) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986823) (lf 98964368621620) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454227497) (lf 127558314950692) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5301723147) (lf 3252619) (lf 945857082320945188) (lf 5301723147)) (node (lf 11745452175) (lf 900803496679899160) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339945998) (lf 7896134310629814681664) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681396) (lf 134155384815676) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147957909) (lf 1008913529384468508) (lf 882798990016872490) (lf 12147957909)) (node (lf 101717107957911) (lf 7896107269240841109532) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 113258020077646) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389369917) (lf 801715503818375176) (lf 8389369917) (lf 8389369917))) (node (node (lf 51129505521677) (lf 113262784905294) (lf 8560181070686570725444) (lf 51129505521677)) (node (lf 4094124085) (lf 113254932774952) (lf 4094124085) (lf 4094124085)) (node (lf 53332555800609) (lf 828739303625916428) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424537) (lf 76969840771084) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 8560117993903508357140) (lf 40134926016521)) (node (lf 88858040197222780681601030) (lf 819738698689347608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 8264979114614571089974) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 107758045659172) (lf 1224996691971784716)) (node (lf 30240126951443) (lf 963853891463200792) (lf 30240126951443) (lf 30240126951443)) (node (lf 15034073232) (lf 7896134315027861192776) (lf 15034073232) (lf 15034073232)) (node (lf 16712130775) (lf 1004418178912763974) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 878304193998700596) (lf 945853784188928050) (lf 12282159239)) (node (lf 35737953558569) (lf 963856089681149980) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 1117015860944175200) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 123158389555296) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 123152819290152) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1044912086343999500) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 765688906493804556) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3375401) (lf 8117333081340843999244) (lf 155653)) (node (lf 990878240020267148) (lf 6641512492847125954576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564859) (lf 136347764326440) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1004393986301149204) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 3211609) (lf 945837291111677972) (lf 79791760605869320014209030)) (node (lf 819750800901554310) (lf 1008889885857480728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098123534344) (lf 8265042165009354391606) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943819) (lf 1004410480452206634) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 878287698908119056) (lf 108857557303332) (lf 9731940489)) (node (lf 100617462112403) (lf 1008889886931681304) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668972421186) (lf 963880278936961096) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 1044943972181205062) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 107214464319540) (lf 9003001997752602951730) (lf 48929945346069)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 14965792804) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 8560054936911655288840) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3473719) (lf 990868890009960460) (lf 1204363)) (node (lf 1269911) (lf 7896017190651223769104) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 95665834033198) (lf 614467) (lf 614467)) (node (lf 827461) (lf 990873288258060308) (lf 827461) (lf 827461))) (node (node (lf 5033517067) (lf 3408225) (lf 91263491948580) (lf 5033517067)) (node (lf 10920940896786378424328) (lf 7084369463003828371480) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 50033081278475) (lf 864793388137316410) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 122607895019576) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 6789203551122010554406) (lf 12013707411)) (node (lf 64324987412517) (lf 85770228793372) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832672917) (lf 113257214492748) (lf 14832672917) (lf 14832672917)) (node (lf 113643749955258445145505848) (lf 1099000918718709842) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88520954912905) (lf 107214866972730) (lf 1044936275599753272) (lf 88520954912905)) (node (lf 136901614297241) (lf 98964368425000) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605901) (lf 828737104602660872) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 1044909887320457224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9002920912068589207564) (lf 9463472261)) (node (lf 4362346513) (lf 1116971880478769168) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 900818886621462580) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122608834625572) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167620109) (lf 3375473) (lf 891810587452260388) (lf 5167620109)) (node (lf 499755) (lf 8265006119719660945432) (lf 499755) (lf 499755)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 108858027065404) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 107212585271320) (lf 1098969576328626214) (lf 86321931657363)) (node (lf 134702322573461) (lf 837755300114546716) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 8322416716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 7748263089678137262088) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 123158389325900) (lf 990902974870536252) (lf 12550643867)) (node (lf 138001260109979) (lf 963875879145439272) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 1044909887320743944) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 666609713080860684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 1098959680723779604) (lf 11208351879)) (node (lf 417827) (lf 1116971880747565072) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 8043744285419708792884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 1004403883113906214) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745239183) (lf 3506553) (lf 107756703416356) (lf 11745239183)) (node (lf 131403384971431) (lf 83570400526360) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040714439) (lf 1008911877969543232) (lf 16040714439) (lf 16040714439)) (node (lf 16443662517) (lf 945863680263340100) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 13086851112) (lf 828760193877082162) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 900805695703154716) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 1008923971792142422) (lf 53332287234073) (lf 53332287234073)) (node (lf 974959) (lf 909801896485879816) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 1117010366271782998) (lf 990899676335767620) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 136347495530536) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304993) (lf 1004410478438940684) (lf 15101304993) (lf 15101304993)) (node (lf 3473693) (lf 76971719819276) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286727) (lf 3359023) (lf 7231952416195958210572) (lf 286727)) (node (lf 778273) (lf 9150269686876188377104) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 7896026214343152943150) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 1004403881905946644) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3359067) (lf 1098959680723976212) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 783709903146827800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 100063074943030) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 122607492366386) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187981) (lf 963849490866135056) (lf 111056580591652) (lf 1187981)) (node (lf 8929061901273753084066) (lf 83571206127640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 981894677446475848) (lf 14698602707) (lf 14698602707)) (node (lf 66528440295513) (lf 111057050468426) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945329673) (lf 963877534855512118) (lf 909828284765143096) (lf 48929945329673)) (node (lf 31339638497305) (lf 1008892086760243228) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 134155384815679) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 9002812823478508863496) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7453367388276404027404) (lf 7158066364012550996100)) (node (lf 1237135) (lf 7896026197850478526480) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 122606686879780) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3514795) (lf 990883183660941348) (lf 13624254603)) (node (lf 129205167055019) (lf 8264961083723387158552) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 864793391358541882) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 900827138058944536) (lf 828753594928267302) (lf 12013756563)) (node (lf 64325524332597) (lf 7600869292068403839004) (lf 64325524332597) (lf 64325524332597)) (node (lf 120960373522580) (lf 1008923970718318668) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905775456441) (lf 134155384815704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6789122479188201341064) (lf 107215269625920) (lf 891820483057057852) (lf 6789122479188201341064)) (node (lf 136902151184537) (lf 963870381587218472) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555702301) (lf 882780300131205128) (lf 53332555702301) (lf 53332555702301)) (node (lf 3285391) (lf 882780299661443080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 9003056020057410568204) (lf 13221601413)) (node (lf 10805813393) (lf 8043744265628499492880) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 900818889842688052) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 122609640030244) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3506545) (lf 990889780730806308) (lf 702640716170477700)) (node (lf 303117) (lf 900803493458673688) (lf 303117) (lf 303117)) (node (lf 6241755205) (lf 927847081589702720) (lf 6241755205) (lf 6241755205)) (node (lf 16846315731) (lf 122609640030268) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 1044926379995103270) (lf 10537312403)) (node (lf 134152566751380) (lf 864776895462899740) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568553951430) (lf 963883577471844430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 10939760716) (lf 127550328864828) (lf 12550627467)) (node (lf 1126004372998078618) (lf 105561438289960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 801722101559345172) (lf 13356032135)) (node (lf 3557105701) (lf 7895909108658213191704) (lf 3557105701) (lf 3557105701)) (node (lf 8486466157489704943750) (lf 8265123228703135580212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1004411579695415334) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222791) (lf 3391869) (lf 5906071588) (lf 11745222791)) (node (lf 1573038) (lf 8043708241229526974488) (lf 1573038) (lf 1573038)) (node (lf 15101190345) (lf 927851479636213832) (lf 15101190345) (lf 15101190345)) (node (lf 1117027414004498612) (lf 990899676537126980) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 107214061273134) (lf 97862440943666) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 85769423781916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 117656066588758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105595) (lf 1098953083654012936) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 119859854573658) (lf 8560280150977884684358) (lf 85837127663781805736230924)) (node (lf 4362575901) (lf 1008923970718318632) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 1004413776973873164) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 6272640659568023879692) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 8117396131735627300876) (lf 1106053)) (node (lf 778263) (lf 702640711807500304) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 7896107279136445759534) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1597603) (lf 891794096455729172) (lf 1597603) (lf 1597603))) (node (node (lf 684626317392527492) (lf 3490139) (lf 990873288056700948) (lf 684626317392527492)) (node (lf 31338833174537) (lf 7379508360984463310872) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012101) (lf 963870383332311094) (lf 15638012101) (lf 15638012101)) (node (lf 8389533773) (lf 1004413779524010034) (lf 8389533773) (lf 8389533773))) (node (node (lf 3422724115) (lf 1008885487811190800) (lf 120952453791780) (lf 3422724115)) (node (lf 1482805) (lf 864776894657396764) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 9150593976835685220424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 1044946171204460618) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 107214598537270) (lf 1044936275599523896) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 810743593928343592) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 8560172032700990390284) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 900799095412162576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953832472922519257092) (lf 7084387492795500675124) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 122607492284452) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3260771) (lf 93462515236900) (lf 13624369291)) (node (lf 1053944579064422562) (lf 7084387477402337886232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314768011) (lf 8265105217603160948794) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 105015709204536) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 963859940656201752) (lf 828753596807315494) (lf 1220629)) (node (lf 33538661720085) (lf 810733702350274588) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1008926169741606988) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 630578717038575624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302635278472) (lf 1008916278633300040) (lf 990899676335603772) (lf 828750302635278472)) (node (lf 1116994424628740248) (lf 100063880069160) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839366271999406604316) (lf 909801897895477256) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3178761) (lf 891787498916200456) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 828743699055018004) (lf 2617319431)) (node (lf 12953329817) (lf 963849493416689680) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821735768159698950) (lf 1008905279020564532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 122610311200804) (lf 1908841) (lf 1908841))) (node (node (lf 85771571798148) (lf 3277173) (lf 882806686598234148) (lf 85771571798148)) (node (lf 11142328850567594852366) (lf 8265042148516679974936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 105560633081920) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 127550328922172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537345173) (lf 927848736091652124) (lf 7231952432688632627242) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 9150449837458353291292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1008919573745631310) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566557) (lf 9002677715489687502856) (lf 8389566557) (lf 8389566557))) (node (node (lf 1286173) (lf 1008919579315667022) (lf 1099005860212703292) (lf 1286173)) (node (lf 4362575931) (lf 109958679560232) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 765688908842614796) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 765688905285795852) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164741) (lf 3195219) (lf 8560090972305744085012) (lf 22541666164741)) (node (lf 56628003282983) (lf 702645113075236888) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 1116991671688364084) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 91265841168422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 3539325) (lf 891820483057057828) (lf 1187857)) (node (lf 1573008) (lf 8265105198911463276568) (lf 1573008) (lf 1573008)) (node (lf 15034073288) (lf 109958679593032) (lf 15034073288) (lf 15034073288)) (node (lf 7986667575) (lf 909835982755938374) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 1008913530592428078) (lf 7748515314347014651954) (lf 14429659287)) (node (lf 31339772813353) (lf 9150512887853136592924) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 1008926171620704346) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 747672310840082440) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 1117015860944044067) (lf 1098999263142838360) (lf 88521223348365)) (node (lf 8389107765) (lf 1008926169741606952) (lf 8389107765) (lf 8389107765)) (node (lf 876579) (lf 122604942458892) (lf 876579) (lf 876579)) (node (lf 3178789) (lf 7231871351402665394188) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 891789696731414540) (lf 1597573)) (node (lf 1319063) (lf 79169937801232) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 95665028431918) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 945837291984273428) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609030) (lf 3277149) (lf 9003056024455457079316) (lf 900803498022609030)) (node (lf 57728185999397) (lf 8043591147639215128600) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 1008906379606097974) (lf 1663051) (lf 1663051)) (node (lf 13429788193594113032268) (lf 1004423675128807474) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 5570453523) (lf 878287699444989976) (lf 1098999263142838308) (lf 5570453523)) (node (lf 33538661834789) (lf 981870486713860124) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443400389) (lf 1117002667073142856) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950943320) (lf 990907373118521426) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107194376) (lf 981891933633462330) (lf 8560172056890246201400) (lf 84628054252200188107194376)) (node (lf 101717107974297) (lf 98961147199528) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 17249018081) (lf 909801896486076424) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8560181039900245147660) (lf 4630618117)) (node (lf 6509830173) (lf 963849490866470928) (lf 6509830173) (lf 6509830173)) (node (lf 15369576645) (lf 7896071253637961613364) (lf 15369576645) (lf 15369576645)) (node (lf 7986798663) (lf 14965768228) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559947) (lf 3260777) (lf 1044928579017981988) (lf 15944059559947)) (node (lf 4093992997) (lf 9150422813661565763608) (lf 4093992997) (lf 4093992997)) (node (lf 1053962173196812426) (lf 9150593969139103825978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 1044936275599810616) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331474) (lf 1008913529116033048) (lf 891803990382575654) (lf 10182836931263069331474)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 123152819290188) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410315186360) (lf 630578718649188360) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107144219) (lf 109964250021960) (lf 108857557303356) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 102262098051112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 74773166751752) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326217) (lf 1044909887320686600) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 909808493555646484) (lf 9597689991)) (node (lf 15101075617) (lf 9150593946049359642640) (lf 15101075617) (lf 15101075617)) (node (lf 127008023060679) (lf 7896134304032744914996) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 134148203995172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723143) (lf 3375481) (lf 101160975794212) (lf 5301723143)) (node (lf 16040452267) (lf 927825091357147160) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339913230) (lf 8265069192104676802624) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724918087124272316468) (lf 891820484734795844) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516339626117) (lf 107212853608476) (lf 93464394432554) (lf 99516339626117)) (node (lf 135802102669491) (lf 8043681221830785957916) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 8265123247394833252438) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792889672658288700) (lf 828737101985251336) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 7748542345840383574084) (lf 33537050976269)) (node (lf 33539064504349) (lf 117653516156968) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1004403881369075724) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473689) (lf 882782497342259212) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 9002839851673342902292) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 864774695634141208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 837769593765707830) (lf 57730333745221) (lf 57730333745221)) (node (lf 876619) (lf 1044926379995160614) (lf 876619) (lf 876619))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 1044942872669356068) (lf 1224996691971784712)) (node (lf 63225610018867) (lf 8265123213309972791320) (lf 63225610018867) (lf 63225610018867)) (node (lf 123159128375440) (lf 8043708267617806041160) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130743) (lf 108858027212870) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 900827139937992756) (lf 9002956961756329164850) (lf 14429642887)) (node (lf 35737953558553) (lf 9150548916650155622428) (lf 35737953558553) (lf 35737953558553)) (node (lf 104575551798932480008470554) (lf 123153624727648) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 6789167505832317108232) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 136352529055856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 1117015860944044072) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1099000914021089292) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7231889365801174908940) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 801717703512834060) (lf 286725)) (node (lf 990879889489035404) (lf 684626313297985552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564855) (lf 7379508373079091216430) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 801722103908155412) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 3277145) (lf 81369766526996) (lf 79791760605869320014209028)) (node (lf 1035927981531652258) (lf 83570400231448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101532535098123517960) (lf 963870381587398710) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943787) (lf 945849386612178986) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 878297594512916496) (lf 1044943972181000228) (lf 9731940489)) (node (lf 102816485367955) (lf 9150593950447406153752) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470404365078690807826) (lf 9150548940839411433544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 878307492667850806) (lf 9003056040948131495986) (lf 48929945346057)) (node (lf 35737953542185) (lf 981870488995971100) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 122608700391487) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 801715504489578504) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3506487) (lf 1044912086343712780) (lf 1335435)) (node (lf 1269903) (lf 8264952072126085890064) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 7084369478396991160372) (lf 680003) (lf 680003)) (node (lf 827429) (lf 1004423673115541524) (lf 827429) (lf 827429))) (node (node (lf 9597722763) (lf 3440993) (lf 882796790993436708) (lf 9597722763)) (node (lf 1400875) (lf 7379517368183718068248) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 8265006138411358617658) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 882806688410271800) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 801731997163995174) (lf 14161191059)) (node (lf 64324987412501) (lf 6862999529118679597084) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482261) (lf 1117005965339246668) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955257345633878072) (lf 120952655151192) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101715631349909) (lf 107215269232704) (lf 1098979471933505592) (lf 101715631349909)) (node (lf 106115288703129) (lf 864791188308672552) (lf 106115288703129) (lf 106115288703129)) (node (lf 51133398229021) (lf 1004403881100640264) (lf 51133398229021) (lf 51133398229021)) (node (lf 3187075) (lf 1098953083654209544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8560235083095773691916) (lf 10000343173)) (node (lf 6509830161) (lf 79173159321616) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 7896107282434980642868) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 111057050353700) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3441009) (lf 909824986230177828) (lf 86321394720907)) (node (lf 352269) (lf 864774698855563288) (lf 352269) (lf 352269)) (node (lf 6241755211) (lf 8265042170506912530496) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 122608834625596) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 107212853018652) (lf 7453367402570055188518) (lf 99516071190675)) (node (lf 134702591025301) (lf 9150422815860589019164) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 136347764326476) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 630578720528236552) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 13087146060) (lf 1044946171204288572) (lf 14698127515)) (node (lf 138001260044443) (lf 1008911876090232872) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 1099000913752653832) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 6789068428839538032652) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 6789149498030877360148) (lf 13355835527)) (node (lf 1368227) (lf 6641530511643681980440) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 8265105214304626065460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 122606687060006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892722831) (lf 3187075) (lf 108856349261860) (lf 13892722831)) (node (lf 131403384971407) (lf 1116976278525280280) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893165199) (lf 1116998268758130752) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 1004418178778546244) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 117660831105064) (lf 9002839868166017318962) (lf 1237015)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 9150593984532266614870) (lf 66526963769369) (lf 66526963769369)) (node (lf 909407) (lf 74772696563720) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 1044942872669519940) (lf 85837127537679366701088780)) (node (lf 4362575925) (lf 8322121768) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564941984) (lf 891789698409218060) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 990868890009763852) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 7453313345080875483148) (lf 155659)) (node (lf 221207) (lf 684626316519211024) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 8264961095818015064110) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 122605479100436) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3391835) (lf 7453367392674450538516) (lf 84122371432581)) (node (lf 31338833174565) (lf 783709905562746904) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012103) (lf 1116992771199696950) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764498567338) (lf 882803389875388466) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187977) (lf 963849490866397200) (lf 1044946171204288548) (lf 1187977)) (node (lf 8929043885775664726162) (lf 1116976278794076184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 9150566955237920948296) (lf 16309215443) (lf 16309215443)) (node (lf 70926621122665) (lf 122609103208522) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 48932092846101) (lf 1008913531129298998) (lf 945857082320977976) (lf 48932092846101)) (node (lf 66524279119913) (lf 1116978477548830748) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 630578720997998600) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 828737102253850632) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7748515293456293724172) (lf 1089541)) (node (lf 1564823) (lf 8264961079325340647440) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 93464864047140) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3539297) (lf 1044926379994693668) (lf 11476787339)) (node (lf 129204361715851) (lf 819738702581776408) (lf 129204361715851) (lf 129204361715851)) (node (lf 99740291233317385788735498) (lf 1008908577555447866) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 909828286174543928) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161240211) (lf 89620398833688) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 31339638464533) (lf 7896017197248293535772) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184259220) (lf 117655261069388) (lf 134155184259220) (lf 134155184259220)) (node (lf 141303956283625) (lf 1044956066809110620) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720660063086346376) (lf 109964249628744) (lf 909834881834975292) (lf 720660063086346376)) (node (lf 864792845495992472) (lf 1008906378532012072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 68725987057693) (lf 1004410478170505224) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 8117450172732132589576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 747678904554389524) (lf 13221666949)) (node (lf 12953329821) (lf 8265105194513416765456) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 927840484519936052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 6376063012) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 3539313) (lf 1044932977064558628) (lf 79174300680324)) (node (lf 499725) (lf 7600959361861928157208) (lf 499725) (lf 499725)) (node (lf 51132458639373) (lf 963875879145537600) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 14965997628) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925139) (lf 878304192388087836) (lf 8560280133385698639910) (lf 12147925139)) (node (lf 134152768102548) (lf 7896071240443822080028) (lf 134152768102548) (lf 134152768102548)) (node (lf 999917328870719638) (lf 9150548944137946316878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 666607515668217864) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 13087244364) (lf 134148203937852) (lf 14698111115)) (node (lf 1126004372998013082) (lf 109956263641128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 122604942032908) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 666609716570521612) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305712375291212873748) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 8043483061248158040088) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 981883683135504436) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1004413778718703654) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892706439) (lf 3416479) (lf 120952453562404) (lf 13892706439)) (node (lf 1425552) (lf 8265069170114444247064) (lf 1425552) (lf 1425552)) (node (lf 13893181585) (lf 963880277192048712) (lf 13893181585) (lf 13893181585)) (node (lf 2023543) (lf 1004423676336767044) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 927848737299611694) (lf 990889780730888242) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 1116978477548535836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498008) (lf 1117010363654537302) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105591) (lf 6272640657369000624136) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 990902974870650954) (lf 86322065875085)) (node (lf 8389140541) (lf 117655261069352) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 945832893937762316) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 6567788564747913576460) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8560117989505461846028) (lf 1138821)) (node (lf 778255) (lf 9150287701274697891856) (lf 778255) (lf 778255)) (node (lf 12953526433) (lf 8265042160611307880494) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 1004411578487455764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3539291) (lf 1044916484390453268) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 810731500911099928) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495625) (lf 8265123229802647207990) (lf 13490495625) (lf 13490495625)) (node (lf 1024113) (lf 1004418177570586674) (lf 1024113) (lf 1024113))) (node (node (lf 5570207763) (lf 107212048302096) (lf 127550328864804) (lf 5570207763)) (node (lf 33538930286643) (lf 900805692213231644) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832787653) (lf 1008916276016054344) (lf 14832787653) (lf 14832787653)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054144109948558278664) (lf 900827140340645946) (lf 1098979471933276216) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 819754091852234792) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 74773166325768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 9002839845076273135624) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 9002893890470824935436) (lf 4630585349)) (node (lf 2214830105) (lf 7896107262643771342864) (lf 2214830105) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 837768495059386420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 101159298072612) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3309923) (lf 882798990016725028) (lf 13624500363)) (node (lf 1053937981793255562) (lf 7896044216647034552344) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1053962173398212802) (lf 9150548933142830039098) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 101161445818424) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 963877532842246168) (lf 8117396146029278461990) (lf 15944596496403)) (node (lf 64325524299813) (lf 810733703155580956) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 119854284357708) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 6124949611188743929864) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635262088) (lf 1008916280780783688) (lf 1044942872669356092) (lf 828750302635262088)) (node (lf 1116998273120780440) (lf 864793387331960872) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12839492374438441861148) (lf 1004413776705437704) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 81367887282196) (lf 4764803079)) (node (lf 15100813465) (lf 8265123208911926280208) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 98963563315252) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 127556167467044) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154255887) (lf 3309941) (lf 891813885987192868) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 900803495874592792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556295) (lf 1116998268757835840) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 127558314950716) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516071190661) (lf 963877533110681628) (lf 8117396148228301717546) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 864776898684125212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 9150593980134220103758) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566525) (lf 747672307484622856) (lf 8389566525) (lf 8389566525))) (node (node (lf 33537051025429) (lf 113262784806990) (lf 7453376426261984362564) (lf 33537051025429)) (node (lf 35738222026781) (lf 1117002666804314152) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 801717705861644300) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 801717702841630732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 9002812830075578630164) (lf 22541666230281)) (node (lf 56628540153895) (lf 783709901133512728) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 98964368916532) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 122606687289382) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 909834881834975268) (lf 10035172900632860393480)) (node (lf 1466419) (lf 963853890657894424) (lf 1466419) (lf 1466419)) (node (lf 123159128375440) (lf 1117002666804346952) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130803) (lf 1004413780866187334) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 1116999921649516590) (lf 9002902918560800620594) (lf 12282159251)) (node (lf 31339772813337) (lf 8043744272225569259548) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 119855089844314) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 8117315064743311228936) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1117015863829921888) (lf 9003056064037875679324) (lf 121506840682645)) (node (lf 68723570810909) (lf 119854284357672) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 990868890211549196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 909804095509331980) (lf 1138823)) (node (lf 1319055) (lf 79172353720336) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 1116988373153185838) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1004418175557320724) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 3293533) (lf 765703198936973348) (lf 900803498022609028)) (node (lf 57727112224777) (lf 8264952076524132401176) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 1116992771199991862) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1044932977064927282) (lf 7584211023) (lf 7584211023))) (node (node (lf 82814444134824463330082835) (lf 878297595049787416) (lf 1099005860212703268) (lf 82814444134824463330082835)) (node (lf 33538661834773) (lf 1008892084880736284) (lf 33538661834773) (lf 33538661834773)) (node (lf 14161584277) (lf 963883575726948428) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 1004423677276291154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84122774184073) (lf 1008913531397734458) (lf 8560181064089500958776) (lf 84122774184073)) (node (lf 136901614297269) (lf 963869282075574312) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817037) (lf 765686709819359240) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018049) (lf 945830694041911304) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 7748542315054057996300) (lf 2483200005)) (node (lf 2214797329) (lf 981863889644388368) (lf 2214797329) (lf 2214797329)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 107758515421220) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946296333) (lf 3309929) (lf 828760191729549348) (lf 1946296333)) (node (lf 2885984269) (lf 837753101896597528) (lf 2885984269) (lf 2885984269)) (node (lf 8634058124478159274122) (lf 1008908579434659898) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1099000916973879352) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836929063844724740) (lf 107212585173016) (lf 91265371176998) (lf 10182836929063844724740)) (node (lf 93091568025198314593222676) (lf 7379535384781250838556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 1117015860944044108) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410180968632) (lf 7231754255613330292744) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107389979) (lf 113262784528460) (lf 990900775847247932) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 102262903357480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 122604674023432) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 1098953083654438920) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 945837291111481364) (lf 10134560903)) (node (lf 303139) (lf 1008885489690476560) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 8265069185507607035956) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 134155384815652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3424633) (lf 990893079265738788) (lf 5301985295)) (node (lf 11745419407) (lf 963853888912982040) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 8043744292016778559552) (lf 13893198023) (lf 13893198023)) (node (lf 13724936101522781798452) (lf 1004411581708681284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312389) (lf 1116999920441557020) (lf 990885382684377130) (lf 10537312389)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 981902374027870294) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056887) (lf 74770817515528) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 1008923975214694486) (lf 909834882774548548) (lf 51129237020685)) (node (lf 68723570860085) (lf 119852807847976) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 76972189777932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 891789696731217932) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 882786895388966932) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 900803493189976088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 864791189114060854) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 1099000915765919782) (lf 7449960523) (lf 7449960523))) (node (node (lf 1224996691971768328) (lf 3506559) (lf 1098986069003108388) (lf 1224996691971768328)) (node (lf 92487031301390908245950482) (lf 981868289167409176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15034024080) (lf 9150512912042392404040) (lf 15034024080) (lf 15034024080)) (node (lf 16577880279) (lf 122608834773062) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 107214463926324) (lf 990889780731117618) (lf 14429905047)) (node (lf 66524816023607) (lf 963856090486456348) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1117015861212676192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 765686707470549000) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 13087244400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 123153624596520) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 81370236092436) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 7305676342096147333132) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p33330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cee30286eca673234436e480791c2201a411c8e110454cde0328234a66b07140fe533380824cc636e84391096235a997c11525f14cb616d80af056d4cae3e988d6a653019407692a0a64f0184036849aa64b01b4328846c81db03b4074802c8873108421c53238c0e008c9505321880e1bf40b9836aa63f171c3cd85dca63b073c0708234a63708f445781e90fd321043f4530384924c0a98cc2ad079517862e385e0a62f101c0b98366a62b229c46fc8e111bd4c4e989931514fa0dfc53d5315872e0e145d3531387320e0c1ca8aa4a623191c338530f80c2011c04a530d94e60f8455e50458986134482252f98842010409f92cd0871320664092f8a61710bc2148530a6132d541ea8b46a60f174c381845d0aa54c1624d84df08d94c0e2e3879b0bba4a3c9085301885a1a3430b52ff8096027a97ec60700460a2a1e6c40507994bee12b85e6990332041c9837d176532065e5838119014be65588a8906f62b2297bc01d0046025297ad2ef25e14bce0108094a5e3018414552ef8c9e192c3c342ff84ca0bfa976c63700ae19a404192eb917e1eee45087baa5d3094c0da52e792620e4c4d352e584ce191c143522d8806095420e480d81ae0ffc3508797252e1ac4916880c879f10141e752e3838a080a970c68d016e0ae296ec7890dae1d728f5c61f0cd1479e35586a70c2d15c629b8570a3b3126c272846ca087410c8f3847b23b1410e240847523d5404e2b48d029f9f15842ad855f1a293f1e7e78193031a3f1a7e7d01303163f3a819d04325ba130c81952df8902187c21c52dd898e410e82184cd20594b6e3bb876d0e794b6669b8d450b4234f296bc78b0eb94b560ba8550a5a700f421d52d1843608940d7443b8c4a10ea425c8a110954b3e10d822503691f4e45087d290f318ac12f887910e6230c47387f911a209bc1cc86dca59b21343eac8330fa94b2e30186050ea548563289214a593100c3d0825d08394b1e350840101ae0b52209c78d07f609241f78412a58b1e3c20852c38b8e1e5c2ef52c1902e1f3295fc42b0baa174c23652bd8e5a1cd43c352bb831a04fa95cc2e9016203c425d481791ce205a95bc6970d32350295ad2b505360a5485352b5a25e0a4486a41b78c4e188c87f41b3836608740db52b3826214521aac3ff06a94ac601b843700fe4abe3db8844a51b0fec94652ad806e10da144c26700da0b8414452ab86b24852954c0ad09714a9e0e381c309714a962e9921b005a070411a52a391f22032945c8a50fc723bc3f140d58de64a2a068c0d1002e0352950c267051148561339214a53f1a2425d84b7004e1d2430b529d8c5e1ccc338529b837a160294cc6a10d614a5e350827305ad4a5605684bca5271d242898596a523171c124928d0bbe4a3e41e88ab915a22aa946c24908294a2e1ff82730d420b5c1098356a513012c91d802ca50f05cc12a83a103694a163a381bf07794a0e2e785c10bcd4a062e884050ea21e1a93fc04f0885081e3688131061d0816102821b040d49f61938115028131fe1c9838118fd49ee310826ea4f318fc02d8452a4ef020493ac7f70f6f23a43db5273820e126404c487f808a041c066473f821a033a39dc73f0ede1cea3ebc87f11f21f5a938c7a7108510ce2108432a4df17fc2fc849108d1498e0229262a4db108421d526b849606c2934c0cb03de07d411a5267820a027a460c8db1181499607a82eea4c7041406752618eae1b7a92fd0dd0596464292ec70702fe0daa92dc10f01314966054925890bf217c4738842a4b3007c00b80a7020e025c92bc1a5033e08d292ac6cf0ea20c42929c11702814946383817f0aa1493e21386b5022e142a926c7f90fa3230c3e8524b8432223c47787eca4931ca43978786a48f013422148dd87fe05a437983570e4a207c47c88dc813f02ac065409d813e005404e523f885a48fa922c64706be01a41455243a482069c0b25241a47608d40d08164a47f1a3405b84ba90071d3c1e54007800e0014401523d81560b6415b523b8246048411a5229902e239c46847ffa4521ffa91cc5d50d5a13aa91bc2c5217548d6566869b15b548ce87882c5217946861358345234148c687282c5216d200e35b82fe8f671ecc40148579142215a917c2d905dd48b647c88c4909f239c42f47a78f4e213a915c84f2453239c45c486190a22182913c17504691eb63d68878917718dc22847a98f5222ea433c63110cd21463d48850a44b218c46d887690cf10a424a84428f5f1ebc433522391ce1ffa910c6390cd1487e07f921d91521f1646587c4a43705e40be802ca43305ec0bb802ca42f05c40b7802ca42b01b41455213905223e4475521187f6104a907c341024a0c3a906c0bf01ed482e905838b06e60e1c5d9520ba41632041ba8bcaa4170de41c78ba6a3430494363830ea33708741128202a33346648cd84c52341466626484cf233148265738d3f0ab634c2903c1c3038e12f2902c4cb09a24662901c21f044e080a900c4d1099a40928b3c473090211f47da4317862e480490190f3063245ca18bd167065a0c5c19490d0a4070c6c19890c0a40348048b3d16706420cdc85f5167a1c60c748b35201a1a6458c1929196a3ff1dd43b991fd80ca01a411a4435884210d28fdd1fb23fa00c401a8fc4a3fb47ec7a5803b1e6547ee0198039007e3cd28fcc2490821) (ReplayFast.packedGroup 6 0x93c97147f78cd21ea43fb53c7a40e13aa9e2c83d0fd722ac2f047af8f5e1faa63cc74f079d31d628685970eee154262ccc7918b21a5463a52f587e24bd29e1c5af0f1a177a9e0c1bb277f1d141df52278ba6489a9dec8c3106d4eee0a8814500594ee615483bea76f01e407e53b582aa06ca9a2c24926894ece2f0934903351f0e3ed87c2a76308449cf53af8ffa21329d6c0790aca03fc90e85e0a7574a8c3df53a98e8e127c2c053a7a6e2066a9d2c0df09b91f263e480faa7471d442cd5383847a02fc9929383115208443e280faa6ff1a7c9bf53a1809603329cfd211270e03ea9cec1d10b311fa63f488f4a0070b34801535983d64d6407d539b843e08b40d7539982e60db29cbc64725414bd63c7921081ef1f1c3f392f501ed4e5634f84daa72719442355391837a16a43a18580a70708f49c1538f849605540ff538d83a21d442cc538b847a177a9c4c23b0f3248429c3c7c710794e163cd9210a7074c9494581eaa70322ac40953458f364d129bfc0d909b54df634f93750d614dee46486b0a6f302b406953778fc61f629bad3690bc14dce12885e6a6e31f7c41e536fa60a02629b6c5c103fd4dae34f86b0a6d322ac46653678f9203f29b2c8690f7d4d8e087809ca6c31a8c16b535f8c8e4bc29aec0fd0f921ac29adc0ff26b31f143f253578f5a212299cc87326714d563a1857ea6a708b40da5351918622929a3d325243a03f29a2d31d24214ca6208931d907a22ac2ef531990961faa989c16b03314c1602e805f0469487e90f9324919f086445947c98f92233a97ac21103d54bb602280cb25bf007c04a52d38c524cc2962c27321454aee1259344a5731d0c46d52b181b203f2956c17f0e0e4944287836f02620c4294fc831115d4a6e41483bca52304c43688310a4fb188c3ae5269809649a293dc42d260949ce1339346a47b11ec97651f984ce4bd243cc33110f1320621092b0920310b495c40d58706035247fc267265123f601992ba91bb0e1446e48fb87f64a4247cc5d1263923de204931891df134496948ed806e4b7a474d3131901239e1fd92c48877108421d48e188424ab246dc5c9253522ee21188ba91ab097c93d48cb885a4a7a456c04124f922860229272912b09a491e441587f6105216ac40105a912be21284ae8bbf171c2ef444d88461132229c42308a50d5e1ff835684ff098413f427d84c209f213dc26104f50b5e20082d689571094255426f84be09ba180c265060121061fd91f888230fec208440f87f6103a206c3fb081910de21084368a13109c284444f8846113a228c42308a1115621184548a0b109c2824507884e141a2bec5c90af916062e4858089b7173426d47b190821ec241fc841107d20c64208830902b210440a47c990821f2210cc8ad04311f9e45687e690df22b44374833915a22523e3c8ad0f8d1f7e45687de802720cc00947fd90661ff23dec8330f79206e419881a913f228444f48899142222243dc8a110f5232646588c890db232c436485d91962172408c8cb102120264658808903b238440e488191c2220242dc8e110b5047e477811e918723bc476488f91de223a415c8ef10551fce47c87f28f5723e43d5488d91f22232434c8f910d120a647c8828903f23e440f48b79186235244ec8c31139221e46188869137236c44d486391b6218a442c8e911091fbe47387ee87fb239c1fe487391ce21ca3b5c9010ed522d647d876a916723fc3b548b191fa1daa3f9c8f70ed517de45a85f68fe322cc2fb47ef916217da3f5c8b70bed08663f882188f971fbc10c47b18fe608623d5c7eb0431047e3e5811e80271ec400947a58f56004a1fec7a500250ef61fe83bc877f0ff41df457f8b9215fa2a1c5cb0a8515162e5854489bb173426e44a9884a12a2256c4250959129e21284a68a17109c28545dd8b8e1772996c26926594c7e124931ea5f7173c97d52f184ce4bc296ac5d325a94c061349300a55719449555325848e4b0a946c79b25194a9e21692a6a55310b495452b38da24aca94ac42d25294a0e1289282a4df018c937525584d64952942c3fd250949e62119278a4ff10a493f52478852491a949c5d12525200e202880285d3102417444eb8baa13aa159c26905650ade13482b6856b09a415a44438852110a2c9c5d10b2512fe21684be897310b425c44b7885a12da907c26b241d0da6203836886db101c1b6436f880e0dba1e8c40507a10f2e20283ca879310141e4428b84ce0a2a143c267050d0a36133828c857309a415c430b84d60c2a187c26b061d14562178514850b099c142446b885611aa2aac5d30aa9154e2e985528aa3174c2a84367880e0d9a1b5c40706d50c4e1358312861b09ac186431184d60c4215dc269057511b6215846c88d310ac234446588561192233c42b08cd12ee21684ba897b10b425e454d8ba615322a7c5d30a9d1076201841c8bcf173c2f3459b8ba2166a2cbc5d10b2d16562e885948b3317442cc5207885a481a990c42b26494bf61d29320a5c309a497046158c2a4bf2928c5d324a1081e1358206a4bb101c92e534f809a219a922c26724894d3602392f302c94d2e31786eca693229c3edc8e10fb5483611c80bf241a08440f25347a42a0a2c323849aa68b05540d742898ca20a223f6c7ed04314d0e0208438a6834b3421c533f822e4be299ec62f0ce2)) (q (ReplayFast.packedGroup 6 0x5526323952caa8f0a4c13f554585b24a82a80c0a1099254027a6cf4d064a0c9c7a54f4d9e9a0cec7ad55438c8a11a2aa0c60b057154fe43d8818aa7b002c229553ba9aa1412a9cc6d90d2a1992a9bc7130cc954d615b95338c064a82a98c68d097912ae050867d095554be31b847b00ae1142a96c3590515508631c9420aa5718dc23d86688957132c255552986b20c3aa93c87d0faa04faa92c4d1086d15563838554aa4717ec2fc84df08d2007c25d5521a6ae49b2450c0631141547e11d9210aa3b0434068551b823a1afc2855519831a020aa8bc79508295456266843a8147137c05685830971016613080a300b2004aa89c019004a1cfaa88c48f0cdd543e00f80cea98b0114a62550d80320094066550b887254269ab8508aa0f172c28452618d6a4982a82c7150db952c600c80212961540e00c8025021a0332a80c577095953fe23d94eca9fb102420182f0a9f702049758666a9f3045c09f54f784de4ebc21b54f58c160aeaa79c03708724abc04054f18f4e210c21c54ef8812100c1765489a9122e5aa76c057010553ae01f818b053651b2a74c60b0dd9521e2038403290d539e02193e4a9cb1014203840929ca0a129f2d3e504dd539601083130c0a0a1aa1cd4e11a5a50e456f54e3862a0c32a70c535241215642b08ae2a9bf180c25d47eb8fd6209a995c115064e533499588fca9bb159c6ae54cd8c3a0c9ca6654db88a617c428454d988a6535e28494d58f5a21523fbc6210fee235252ecb010b3e2c1a529c55b1ae528365298a0d0ab62972a69c61d0e2648f2a68c5cd01be0862a67c6e90e6d493608a83232499533635b94b2a9971afc3f754c9807e0cbc0c5924ca98f18c424a927ea98b025ca61c01f01994fa69f481e8a983064c04154bf89be48faa5ec637089952ee2c19294a973018c23554b78c6652d60248497088552ce38986dca963043c04b54af82621b4418954ad8092110aa55d32b027d52a623f8438a94f2ca459383d9166d52963898c58a94700fc926c13f249a2352a50c47b0c6e527e02b8452a93b00fc09f924d04dd526e239863723d552660219456a92f191423554958d7e04742845493831e04fa54eca9f153a16845515491916e1fe2a43d4870761219e0248866a91f1adc36e548d81ea0bcaa45c5270bcd5226a44837b07022a4aa44ca7906fa2e62a43c7750f021cdaa42c3ab2907056c0d85481880e102403082848a8715842a1547f87d6239aa3ec799273f09149cf46cb8d9e1b2aa3dc633248d51e612b81750bce1dbc2a954778de2157438e53cf81be4f3aa3ac7ad0bed51ce0ba81aea78722ac41985df041216029a8c5a10e861e3411e93c307ee4d42a38c47d23d551be01a829b0c560cc4a36c08324ea09baa35c1d10ea2165aa34c79d0e71038607080e30059519e2e094658f3a4dcaa31c08f011200b29c3d387082951860dd87450779517e3c685a10bbd517612385e0a8b71bd40b683568a8705ac3788542a8b32a2c34b8a8696772e4c1c18b3aa8af18b421c54558ace156c6b75289815609a494454538ac6159c2ac854d15a150f61c2943ca8a30e140b486f306ad513e95b8d7d0d3634f2a21c65d17f5404e7e78b0715aa157457a4fcf9f9e404c6b3543fa87e510aa26d2e104d2166c05981cb05721834016544b8cba30129b5c65f26d55126a24944b0ab2343c2d08d1ca8972d6c2d78d08a893158c2ab8d61288f16846b7543f8aca50fa2aac17f0aa951162d08a74a8875104683856715a151062ac855b15b150fe2b1855715f150f60b493b2a87707040fe51e1a066132c26891e0a873159c9045437825e04ac11a4b878b5616b42cf8b86a86b1a6458654338a1a1532535d4330b5616bc535543395d216b453a543182c207f2a17c4990ced321e0b4816b190d4ece3c982430ace4eca65cc7450e8632e2a16c24107d61e3c1c48410a85710140e28234a85307141e7540782da501a9fcd3f9086d4e1612493848cf31d1c0df8829077d19de33b85f90cf148769e1921d01f5509e0a4815900591f2e3e580faa84b091c2e380fd0f7e1f143d588a9030a1782a11c04501954d6e286855083cb4d6c0f25419a832072c185542180aa09faa0cc20728320c32a0fc139046e07a2a0ec23d2785506e0cd87df104d4ff69fe81e89717506c5c585b11a7d506e2d785ab16dd50663678596a82f011c04b541582ee0d9aa09c2f907795046092830aa50b20a4942540f82fe154aa06c1750aa54d469a8875ca8174d442ef5409885e10b42ca54078dea0d52a02c8a30bbd500e010816490e31ec4438540182da1bd446753ff839608d29b2d36501f932ee3a2874319754ff63f3882ea7f7143492853f98cd24fde3d48844a74f4e9c20a53cd880a4f329fac047260a00b29f9c1a9008e4fc69828094a7df0f3c06f82a7279545067d19141052243ba9bbc5010a61079e9bb81e6a7db05cc0d8539d856e0acc346939ca7d701dc07e5211a42207ac9f4c7e710794f9e06c80faa7cb4ebc21c53e381924a929dfc1bb277d4f860e081c300594efe1f293bea7bf071c10153dd846a0d8c17447cb8f8a1f2a9edc66100f64d729ecc24b02aa4b440fe419d8bc24d240ce53d781ae228c45492a30f8a4b1c16380faa7ab0a0403753d38dfe1e1a9e8c49f279f1a8c26d53cd8e960f34365c6cb0f0d4f2e35182d4a793) (ReplayFast.packedGroup 6 0x3c3c28f8f0b0bb619fc24184771b6e568477b467f8b9e174c2e88d0f1a2a341ca2085a302aa2d8a2edc5cf0ba617442448ef70a6e3584a238d668af7174c2ea86390c6e39bc9908ef689b721c426d45798c3e120414f86688a7b174c2ea86390c6e135e73593211dbd0bee28185b91cb61dcc2e9877f0baa1cdc33f8ee31de63bac38982fb09ae39ac2bc85770a7a3b9c23784771e623b7c30284648af339ac77582310b9e174c3bf85d11ac235cc4f7852b0ab64acc5808e9106de06a464d83531d5114f631c82610e26187421285771dce3cc45ba86b30fe21ea433482931c81135e7798eeb0e26187421285d30ba217549908edf0c6e135c2bb8ee7085e4acc7988e9116ea1acc13287ef11a21b741928e4089af08c42e785d30efe17446b08d7313de14ac2ad92b31e622c0430281a906d64bc217dce5b1de63bac38980a1084a361c3bf87730e6e173c2e985c50ba217546d7803109060bec73593211dbe126c67f8d151a1e341c26c84d70bb617642bd85790a7e14f446742fb9dd6120c77987130c3a174c2e882610c720a6402a8669117222f491183fd116e5084295842f25663cc474886b305f61b7233fc77f0b721dcc39b85031cb6187c01e9589109a1ff433f870d0e2a1c4c75c876b1ca20a4c46a83252b463a6a3b5ce5b0ba6175473b93210ed61a0473b809b0eb336fc38c829f1ca11c6602b84730c3e173c2ea84f701ea53ca386c7591d391a062e985d51cee4c8477f467f9cb619fc31c863729b119fe72d8f2d08fa00f430f95891086213c78b8f13108a1ea442687bd0f4e10843bf87730e6e174c2e88e9d0e321c3438d8ebf0a563cc4302867f085e4acc2228ea104ca1fbc3408e7f1cbe1dac7e7809b1b8e205614f94ec8137011c0d4806101351daeab5849a8d0311142e785d124f211442ac856109462bf468581a9093519fe6c692231cb6174c2e285d529b23c1c13087ef0d0619fc340876b102a119495f849100a6371c14c866701024b1c13e47598c3e17c431c863729b200f42e985d52b12212445b86d90eb2399c9908ec6a9b3174c2ea8e7f26423c1a74ec4cf007a187c21085d30ba23a7478b8f2d2b12210c4278f130a5610bc9598ea104ca1fbc69c8b758b9e174c2ea84a31aae353c2d1855b16ea0554ac74f318ba61744ab24f138ba617442f986b32a0255947924e9d807a187cac48849116e3a742954f03824a0c4274ec61f0ba6174409385150d66294e3aa86d88a0716e472d85d30ba23c4c79880a10c3a53642818eef14a63c7c21792b31d3a3ca435b847d0e264cc41928e5494a73c4c2dc80a11cb63cc4a6c959d0a07396c798861d0ee61dfc28f8f1f0e6e3ca43898503090611dc6e195a11e05140ead884250b9e174c2e885d52b6614dc78193212b4239ec6e1826100aa0a6433488b9117e0ff43dd850314a6020aad9c5d30ba217546b08d4f093e34c2a6cd5b10002001401e80311dde370c28f95a11e3e3ca478186b50a6e11dca6c55b18ba6175431c86371cf64c8478145b98b72383c1648e00ab5f15dca8d55478f521992764c6c7024a0d1418845b98a4214a405d8e5b044608ac2e88ec91c8239547268e490c3e00f426795890aee210c4248873113a546c71a8345040638f40f185b907ea2cc2764ce5b0a52148401d86210ba617541648ec31da63b3c7668ec90aee56244219223109e21cca80951b0bde17cc746850b0a0a4684005853706a23b1c99095471ccd56b69ab951aa5e7006497955ab8ba2175495454dd8f4e21cc28485070be2127c22653c1820e0252228c05b0c7e114298ac5671a9d224608684f68f4b1eb43d24831826a14c235ed3150e49016635b87d50c52108419388ad022a1b7c36e8237037a1af418082ff0b5215fc1f281691122225c41188310f62514402c93c09daf173c2e985d10ac2537272dce5b05963b5aad4c063257d569e33e84c70aee129aad0c5d30baa5682ad2cc551656168c62955a3ab1a14aaad0c063091a119aacfc4c524d95676280852aab37174c2e885d5097212dc012860b0a2956662e885d5016e1a3425f55978d8e0c42acac557153d561e2e785d12b1e127cac3558f8b9e1754ac7559381b603741fe5591916e1b62ac7caef0ab22bc2ac6c5d30ba2557aac5c4890a595626267926cab0f2bf42ac8b0094e7088c11585d11602168cac38a7296075114ac48afd0b5e2c0aac4c5a30b522c22ac3c16104012a762e785d1153956162e795838ba2170a9e5c0df27955606ac085d30ba2358c2d18b7eab03174c2e885a10b5e2dda966d2cd027555fe2b6957d910a2112abdc1fb01a155e63cc869f048a55de9bd8414a64b1e5c9929369a6d21ac2abac05519014dee9bd883aaae709243cd87430b420faca3f9571a77a1d72ab7c55d0ac62fb2ab6c0150bf2110a7e7c70b0b9e174c2b38fceaad70184ab4c0470352559e0878094aacb049c28a556387c232d2ab0c56118cd557e21792b2aabb043c987555b86a20bfaaacc33b04dd555e6f493211ba555560318466a42316c490853b181260bd2908c0c104721e2c1f893b12421554e3a881d1079d001e31488d111ae205c425800708711af635e874506014e4e0369392a88b29bca228a70a583045435b8327027e4b041805551a7ee199aaa7c61d296555361dd82b890f71f4c43d813f0ac21422aa5c05b04f9))) (q (q (ReplayFast.packedGroup 6 0x148c52e95b0903308c43bf8e6d06da4afc010830e8cff4c4c03886370c7208c43b982230efe195433f8135031a06bc40c94d90e6e1c4c54448198cfe140c3638819066a1daa40cc6390c6e140c18a86350ba61754ae18e6d0d030d6418780212a5919fe31b86390caa56743b5867f29b246841ac8e6d0596571233fc76b0c7218dc28183372b8d19662e985d5295517be28183310ed5140e31b86390a061a022bdc29f04dd14f6010828a8a17524413745038c6e18e428194d90a1614f433f876a8a1715ec31b86390a06536438994a50efe19543b987370a1656740ad85251031142e2bd86370c72140ca6c8713294a1dfc32a87730e6e142c31a81350bde196428b88198b9e2c1c53995b08cb308c411181af073a56849788e6c8bdf15ec31b86390a06536438985e90be21b7446b87d31df6045c460876a8af7140c28586370c7218d432c857b026a06342f785312b965684387ce6d0d3b0184a96457b8c7218dc32c8efb0efe19543b985030e6e536438994a50ba2076cace95570ed6058433f853d0a4a56acad8857b0aee1c3c5c285b11af119fe38985e90be219fa32cc6370c72140ca6c87130bd217c42e985d10caa10bc95985ef2b3a1dac28f94b28bdf18dc31c850329b21c4c2f485f10dba234440b8635031a572c2f7853d2b4239b474992f1022a556a2f7c7130bd217c423e93328a0718dc31c85e90be218d42e985d10bde3bec21792b30a42147436285030a7a1454020847d0226008421c92f9257e210c0c68e6d1b663a4c40b869c8bdf18dc31c86550bde20643b586592b6920662f78819153a1daa580c7b70f9d2a7631c86372b96120c2f48655006a0a7c13787fb0fa61eec041800b1539206628586370c7217c431a86552b4239b497880612a5a0d44749876b023a0bfc40c87d3153b56d4460c03f027d1a76aad92f08cb3060c0c695cb2b4201247368ec700c20b2404a81052aad17be2f4853d08fa17bc2938503022e010421c884d0faa05040ea95848bdf14f423e85010a1618dc31c85e90be217bc2e786552b6214b409a834703b6555c3b5804327ca5724266829f0cb2210c42395cb10e623040d4869d153a31542d0855b0a09142e31c863729c23bec732865516021dac14e959d03b6555c34085e90be24f9429e95ab0af614a4a6c950511a2236443987fd04de001428585770a4a56c29f2c04308fa4f92a70c65516021dacace86390c6e3994340871b0bd217c4290851f29b252ce29e867f808619fa580c6390c6e3994340871b0efe19543b9873d0462174c11185d10baa04d40c781b112862c0408b81151df64acca55ce932642398a580c231044604d40d886370c721a04732818f0efe19543b9873d0e36173c58385d315f2155c2e88b010bd217c42ea92f90a7a5384ac3859f0af656c495485232aae536401c94ab29653bee2e985d51ce64c8477d55058bd217c4a8255cb8ba617546d993211b3957262f485d10baa10dc26192a90af5529636986370c721dcc3bf86550e6e529434055c79d8e57162e985d52b874c847334e658ba6175475693211cc9555e2e985d52aad034e00f80d2ab83488c3da55bf85260a7c6ce476b8ba617543b555bd81560adaa9ec7a72a7956ee2e985d52aa956e63de8858a8db0154a3655b78b9e174cab0d5b72ac22a7aadbc5590ace2a6a6b0c5d30ba21c6c29b8d60ab6b14a4ace55a383520414987559d83b6372cac7c5cf0baa551a25fc5d10baa02b425f558981561cfaaa3c10d09f5540670f955f1c1122462e785d51121526e23b84731dd5511e3d39278a43f091c90f5331821a027a77bcef7172138c62cf8d7883b70b340ed9599058e38c2348c6910cc94c4e31c86370d013f3e23e947127ee10da798c6b50db93c4e01281649def35dc2d18d7c9d3b04940b24e27823a0c0270dd3f7087136deaa388449b1b043c27d4d878a6e3ab264dc48111c12dd60ea85c28bb718e402a829904f90bee023956683b70bec0ed85250bb600ec5ba45db9b0e363428d8e4d1cb6149464d8e3d0a4e176c72f88490d6a22dc6db86dd07ea1b626dbc7131ca1363629382c91b0e396c2928c9b0a36176c76d8e5b0a4a326c42287a90ba617546db826d1b1a526c76393211cce18e4a388ece9b6f146c76686b5109222dc36e8d8d8e263b3a6c3c5251a1f390467fc2c91d85326e310861f1c812dd601e8e40917b0cdc1928e8c8bb7396c2e785d52b3e10e42ed846f10e3043c27b476b8c7218dc386ce2d2642391233fc47d2661176e7858ee31b6e109c47645b984921e6c20a928f263d0bee0ed85d10b9e088c11580bb03fa170a0edc0bb044608ac2dc81db1c4e386c0ff82fa8a07174c2ea86390c6e38149908e1685f713247158e5b0ee6173c3bf8e230e6e1c4c3868b6f0b4634fa0edc5b90a060bec2ed81db0992147c3b9877f0e6e19fc387c5cf0ba61c349048d3f02aa168c5b7470d8ba234e233fc4c90ba23c6c2bb8d3883b7140c2dc82fb0bb6132428f8e5b0ba6174433f870d0e261c3c78d85770ed6076c69585e10ba2076c1b888a70fb621c49898ae090e317440aa8b6903c63b3a0edc1db04862da40aa8ae08ed7173c2e88d348e1b173c2e88f2d1e4a15dc69a85d30ba21564695467f8cfe1c543898eb88cff3cb438d8ebe8bb7396c78b867f0bb61c4c787467f8ee61dfc39b45db9cb6) (ReplayFast.packedGroup 6 0x1474ac780391bea3c6c0ed81350a4607fc79481df01363c3cacc82c71d11026e2bb84c916d100e6004851d013600e42918f1e80731dac29b865506321dac004958f08ee026c31982310ba6088c11585230a5256740ff84bf007252d40d78dc3031a29b225fd59d0462174c11194b5035e370c0c68ade807337e401c80c1097e52d46e144bf80ae063422995b900fd07860c68af481371dacac780090b9e174c111822b0ba2167404d85370a5207fc0f084bf1a5a169c6ae44bf8ba617443ac41e18b9e174c2e88b6716ee167c5bc409b8b3a563c004851d0c66088c11586551be2076c09a81ff026a077c11885cf04461744a5a81af1af236ea004c76b08460c642e885d50caa526c5c2861f03c2076cace85210012026c6fa8e511e363a6c12f80430d7e12fc3f78843086e130c9548f0e897f19ec33e84bf1e1d026e004865503c2567429081db170a187c3b5949b013637646f88dcf0d7e047429b80432a15026e004865503c25674290876b29362e1430f8a5d0846111418c809b093656ac27b825f008610e4421884510e61ea4ad18719053a3acc7588e8b0cfa532a38cc521063251c438d85271d663ac474595af1d7513de2118e351c9a392413285370d7e047433e8e60813719540ed959d0e321daca4d8a5d084613dc04d88151c6a393453985370d7e0474a844acf90e6142240ac61f008610e4421884d10e61ef440a8dbb1b46224629b94948e331c644484a7391da366238cc1830ed6297422286551cfe126a004c65503c256743b5949b03b62e1452e91a106b21c64004861f0632373c6ee8043053a1c6c53940098ed6526c5c2865503c2076cace8a5d23420d6429087190c3e0c64ad58acf1c763acc75880430a6e19f4261843910861e9c4278453001212b42bb85271d752b3e3b58655170a07840ed959d2936148452e91a106b256ac38c877f0ee61cf45678e4d1c9235842bb85271ca92b3e38d861f0632010c14e8a739c3651c238cc61f1bea394475c95ab00860a7478784c3086e21343fe826f06523b3a27bc77f0caa1dcc39e949b14e637d47288eb9053a173c2ea871909ee041c6df4a7394e61c6c4488ddc94e7174c6838537112237c2494c343061d1f2e08b81151d2d1d662d685a31a551aee1d081b08d731b1428a46659bea0b2476741e19b1a2e143b5949b0c3e010421c884d0ffa1f5409a87cb0cca167429685d30ba210bc95981e11b7e3a6c72883230af507862e886c50ba61454089842f256606346d18d99064605040f08daa8ccb1f2c33285191e5206346e146658f9604d41118231035e1dac222865509362e14a4d861f008210e442287a9108621cc3d385cf0ba61ae40c68dbb0a6e045c3328d028d731d643b546658486111418c85c50efe514c0c6855b0cca36ec6c1844d0a121a7c3cb86b90d761fcca0247cb826a088c11881af0ed6111432a849b170a526c30f8041087221343de87d5108629743b985cf0ba61dfc2e885d515a22b4c5678ad5125233fc53987cb0226045c08a8f1b1d2e5104363873d0dd254a23e5c44b0846171409d959307fa08f40de84a51b12362c6df8f1b00fe150405e87ca9b13171429f85371b12492c2be4a73826a088c11881af0b9e2b542e88ad30ba6010421c884d0faa1b4c3628515022629ca67fc1350ba617442ce85a30a5a04ec36281130a292e163b5949b088a08c42e785d30446174432a8eeb262604d45c28daf093606bc0c68ad115a62b5429b8ee70a322b6c2d08eee970b390467f8b851bc94c4e775876b29362974222865503b656746f28e410a423b9c29b85271dde4ccc989849aa667174c2e88d010aee56ac77153139cfe3bac3b985d30efe19540d4873d1d521c6c14e8bf0a4cf1b1c3765209865e09ba73fc0451cfd3a4e7498e35066a3a32749c323063e38f273fc061278139de05582d90565297652e8e769cf7147439b4e6f8f56501252eca5d1cdb173c2ea84f49ba716a45bc4d9d800210e252ec76b14ba1954222849b1b1b173c2ea8d8c970b041c583c5cf0baa13ea52ecdd31cde1dac3b9877f0caa29745c28e7a94bb374c737876b0ee61dfc32a849714ba147c2948e730e6e2c1c29b95b294bb36743b582310ba6088c2e886552b3a06bc0c68a5d0a3a39cc29b857715e529763b985cf0ba61dfc2e886550e6e2c1c52e9208970b148c39b8b070a2e2e14ad94e61a8ea14226e9d5991cc256ac6e982c31ccd35e60c69444970b14dc7394b079cfe1c4c73b4a9d85b20f3a3b5c76b0e1929ce97c813b26a22b6a386c5d30baa1c3240cc10d25fd1dae16595c689af174c2ea84d68e1f0d641d8469d853e188419794c9001653aa33fc4912b75196602292668c6b045ca4945ef902e09943f783010cf65532281c045020a026218cc6550c6a18e431b85ef2b9656a4736867f03b65674aab85030cb20c64ad18e648a0718d431c86370bde572cad4876b0a061a7473283291d8d1a76ad4870e8cff18e431b85ef2b96140c31a8e6d0ed60c8c19786590d3a39922f7c5ef053e1daa2f7c6390c6e19fc73685ef0cb2140c3b5831d2b8919fe31c86370bde196428185d30baa4c843b5831d1d8d0c6628183190ed517be989848300e2140c18a86370c7218d411887730b9e174c111877f0ba2175432a867f1cca06d439e81930bde1c6c56c94d90d8e2064990849b15ce)) (q (ReplayFast.packedGroup 6 0x8b405c9216a3c31a1427084b6a06740cc26991e0916b0be445a882b26a10036006845284ff016c13f563782c20812b1ac5bb1af10f7e10e85e687bb0f741ef8b56ac63204441247e987ee1fa2509c241046e284a994c79b26511af63c986f10ab21af2b0bc3032c2e0f32ae2c05b2b89460e0228096a137118c037503b89ca5032093c1270a55116e22d806e935740ec23d90489247249c1bf8922932726ac1be89929c63426c88d8323230527de7189630936b159c2b489b4937326e44fb8565128110463ca8410994f2d4465383e519c958ceb198b7107b22d02b19c84107ae32cab18cb8b1afd38c65c58d47171638c2ad8d5b12c6658c458256338ace15846b256318ab22bdab17c64908d958b6363830e81c7038c0374c958de21bcc64a562b849208f41218a68a12f425c88b5629ac5211f42418f98ac5346dc23f8fa4ac4f47348d984811f4158969929012a87f19242324ca999d22d4c1f28ca8a02750fc809562382d605a464155e9abe657a21e9c3d307d20fac5a45621958a08dc5a856138d8e584ab0fd6212c3e588c2ac89b0ac4358844fc56238ac6587a8ecd1d90c92126ab10c9e70aae26eab0fc9e10aba26dab0ec5b10b5234d2821c0a9014e08d22a2c6f1088e410c2a2561b8d0e0ada5f8cbfd0aae2fc2b0cc0b3046957963b8877d281a179c32495e49a3358646b585571a3158662b185591a09585e112836aac2b10bc214852a81a700540695613abe214c2b08c4811e8d583e00b82b68fd31d0c2d481bd0fd158362d585a118a5582e34382b4930f1a5c34c8c5a924f249c1c28986921324241c28902ac13190433955ff8c0a182c35752dd8b9a4ea43a395fe8fd307a43f492dc8faf0e2462c45438fae150ab03c36b06d205ec9505421879650841e656058a1e1542b01c4570a9958060258164abff223c45a55fd8c8219c29fed35107ca06ec9fe55fb8c8219ba6c6c6a91b1957e609a86d30a6157de18483cca6934d240cb55f582b63162af9c42f08561532af8c26b085e1b4430b55ef82e60e9497455ed86724462af5c18d209d57a690d85528e4f143c96a47238e4e1d7c39155e78a1e1532af2c77d28e2119496a851b28e5578e1c3947ea65309241f49328a9971bcc3c994caabc302bc15b55df8e8606f43ae87e903d157764118354ab6b1dc43be95b4a63b1e6c12085ab263a50b2aedc30324b957660bf836eab9b1dc43be8736a6374c6c2ef4ebb9d765734aeb911ea2cf156c5f84f4d9e9a459aaebc3270676433aaeac21b0b2d21062d783f11081574e0b4924aa65316b499455d18f364ca23f5c79304861faaae7c7970bc1573675d9062a087084c26e47eba8a2159c3f54fada0863eb2ae4c04324d9571e91d818090bb21742435205a40a4034261900eab8b18fc22a55c3898610eaaddc17f06d956e6021826eaa97237c38e51818c7e552a46ec56911b9425e84b83232301239e11d83f111cd56d637387369eab223c41b4f4d9e9a3d541918f8ca517146492841ed8b5e507494581ecab67000421b55b19af62c2c2ad8d6aab530e6456355a180d20a2aacfca8717920df45d85599875a0272ac9d29106dd561e34b8cd8ab0b1a5c34c8cf8aab7350c2ac8d2eaaaf01b4950550980d25422aa8c6970d322f9aaa6c56714151ffe31c85db0ffe199a8b3cf4d1ed93eb67de91671f59233e3798169119d55163c982430ace1782a61c01529850cfe41c881d067d542e82783272141238626188e0aa130d7c14548e391c654247b084711ec5542623c847f21e9538612494e091c73d9c87d84752209217642e88e2a99708f4a655505824a0c3aa75d23b02c9210698f928f108153863cd93c5108153462e084faa997158c35ec6bd0bc152ae01b94aaa993124c0319542a967126404e54ab81024abc47054a591be231a172c2e50d5d407e80f84c32035524ea4990f709963f72a49c4d109863f82a48c0ab019d5206094830ea8eb2f8c34d8c02a8e3018c234546398060fbc5e454618d6e04541805453aaa210daa22cbcd07f22c5225fc115097d510600f82b6a84302cc15b4fcf8c3e3f3a0cec24303394eb611f93ac94a7188c529526186724982926c03f249947e6a4091f89203102448051c58c4a471227bc5a309ed15ee310857aa41300fc904540f807a567a01cc61f0071501620094d0a7a3037c9e853a9837e4ea294bc401252d4cde3169336a7ff0fb49c453e5853250829a8c3e528c14bd611d92f491ef1d3c47b48ef884223ba476c42111d921063cd8840a66f010c21b4c9b8c3e326a999c62929514c96383940ea62719043218786a567191caa2524b8de60d528e2c4c3086546d60e38596a35f01ac2335073844a08740ff4f298c9211a278fc06704693c3e7879073063a4182787c335063e432a777c39f050d3aee75d9187067641d275dc32506464272744c34104013986977828b02e24cda70dc6cb062124de1208198926b24d449b861693cb27942ad89f69b87370c26684c32389370e8da84c7235d3636352861691f71e6c47d4d8981b21a7c26e4d7984ba1e842f34d61816a162c25e4d0781560ae267fc25311f2518c2e893fe970b093c20e4a738dd21cea40ac69f264913de0de84f68eb308f40f44719848e517a27bc23d03d512fe35b82fe81370cec1938e34807311cc9a14009844608ac2e886550012) (q (ReplayFast.packedGroup 6 0x5b861658ec0adbf012c06756dd815a033ab6dc33b0af5000e42987a710c6210c2548003086d5b062e685c92d815b6628d8deeadaf07ec9d056d58a363c629abc43926ae5b4e35a85c90b9614122d9c5c90b8e16cab68c0ad005910ee2e485cb0d6a5b4421d45b38eaa16cab68d3570a095b3e3d696b8ad9b172c2e3818d0ada5ae4b65c87311055b26a6a96b8ad8f221c42a44a78b9a172433e84a6ad8b06342b654bd8b9a172ca5e56c3910e15b2b60c0a109515afe02084352d7b4d5cb5c56bb83be16d2b5cc5c90b96045c28356b789525ad64278898ad671e9ca5056b180ae113ab57c6bf05fd4ba604492e8ad5b19f425656ab8f3a4bea16bc0df05ad574612495d0ad53101c37e8786aa6302dca9856a580da5a92013c01b004e033a8fed1fd05195a9e50c807914f1288654a807714415a963288468ad4701f403d8a04ad431b2c18646c98d9a1b243c3569f8c8e0a2ab4ec2370472281a909c7890e8a4efc909875cad372b3451a8077179d1b0636186c10f0d5a6611c83f9017e07aa9b0d2950e9e1a341e7415d829a057c076414b829605740764eb981be4d8275aceb91d6a08d29c2c79b04924e12b4bc6f90dee185a122c79f07522e1207ec24501f95a561d58676ad270e949cc53878df61cda07ed38701f94dc69ba9298924f4dc4493545d8f2e5172b48c4912cfd1c763c8945d114e22a446f88c90e3a5a3e3b286b0ad1b0e5c94640878df6154a042c08700020212b45c465287e5a263268786ad0f4b440ff45458aba1512b02c79d0bcd05460a88145081203b411a81c32775529632e8ba2a8ef4b8417446b98a661ae429649938cba1a84a52947691031e444c942d78d464f3cb0282d68a8b1a7c3c8865d0d62231c466888110de1512b42d68518720fbc626568587ce0fd466556838c16483ab40d2c905e95296a5286b0acff018c04c542d87d61e3cab8942cacfb1a2425b56418f225902ac9c17f264a49449ee9592acf705cc1dc560590de204aaf3c0091cb5050e3168117293904f60a180050279574e32284930ce545d608b811522e92c4e1ec8b12976f2c545e683e5176d573e3cb878d19d152a601994a8a4c3188c93042e58d0e0b92509c23f14251bfe37f9604ab770e14ae9556f8dfe579a9d2c6a327494cce01b93328af700d42bd47278dfe1c9aaabc7072b754f76328955689b7173426d487b822e21ea8ecc40927b932fe65f91d8a29b4da4ae74bf197e255ba794d1a521ba0a4c89a4d0d89ca3ca25b0c65f0cc6344c68685a316c142de85b829d052e42aa85bd117051e4532854d0b71a85277e854967b13be335ab3dc39507322b0a9a4c2cd216546a61219348a16f34f42b38ae4a15b0a5c14e90ac9ffb44ec14990e293cb44dc8d4829321bd277e1c98ae69283277c4f2894093bf3ff449d856113bd3ff62b385591269190632086310ce53f567ea82cd058e42da7eacffd05823f7279ccfd51e713fee34284b69fab0b3c16282cb1fa93ce679c8fdb05823fea79cc2cd1e7159e65fe8bed0ac22a12357c6410d5d59961128596913749b42d988479136211aa7bc62d008653da161cfd30586427ab27cff51fba0a4c81a45b9938a16e44d3564dac9a593a7b4cf692cca0a7c148914e8c97192c14356779586156c667513fa27e3e8414890eca2cf459c54485591505459e2b3916685cb192c17252778c4211ec02b927697572a045e1837d175559d67de8f7505263d9a79cc2c7059e42d2653cca71e71400e80190b9058e3f92653c2c7059a3d625a1cb43194d59ce8a68291222d589eb149626ace32f041f68b16acdf092411e8b14acdb198c3308b0a9fdb0b2415e8fec9eef439426290e89ed33ddc7b482931f8159ae7f482911fed59a679b82931e91599e7f482991fa5599688d8299215944e65ee855b150142a65408be5072e2f0a7bcd10f053242a27b8d1391ee23dac7ab82971eb93dc67b8829d051e3de27b8cf711f2944e689c82a1052a0a6c8575139a272428c14c90e0a2730a7c1489138acc71ab417656618c960b849504f7185263dc2b2fc2930fed597601b92d2acb71ad498c5659a1fa429c14c8f609f0b3e141498f6eacaf1ad436f5655acaa3e947af82931ee55956b2a90f105324292b2ac291053e450ab29c15b035d59467c990dd052244d2b15c3d72c5555be5eb8bd30ab22f425f8d56f17e1593e5eb8bd30ace29fab26d64d0ac61594544564d950a15a45fe564b8cc619846a15123a2460a6414f909ea24742f414891229e733ce41608f34a0070b048015649a0c2062c86e5277806a49dc1375647a42e06d2b10c04125a54556313826e836f18940db4f7d9efa0b047ae4ca3a2aa0b0486a4b3f967e2d2c1f08ca2a7131a1c3574a7194e258829b4c79726d14dee3cc937b27112cfe1f683d5167d58ae0dd951eac4358acb105645a04e590e16690f0968b0fb41ea8b44ac83573c32e93689327197435849239246264a9e2c98f13aa256c4e2899f13d61bcc2d392dc924f1e6420a492392460e5c4935385a78a4a32947c2490f3617849479384ac7f063483c563d8b5a34aa65fc42b0852126a538d62b048208ec5384b43997e0f641f88b42997f32fc1eb8b8cac7704c4298529f8e8606f42d4857e9983507494f93be9327264c4a14b4799820f641f88b4699832e4c1eb8cc0a0771df481d5639844a) (ReplayFast.packedGroup 6 0x40cc4df89c5138e09243cd937c92cb0bd4177840b03d509fe31f827e8b7341b421584290936400c014860d056e07ac16c859d085a41dc279971d0b721a64a4989f305964c0a2dcc40b0b7225941b8837b25ce5c544c55077805218348369003056e07ac20582f4a0db00a400e873e8a7314e42bf49d1aefa5e1c4b041eb83d60bac4d349b3a0da41da4cbc791132d26863e288a90bbd265e06c869f0cbe4d720f5c1eb0fca5e14bbb94d0922f0d8414547e592ba1a5c4b041eb934e07acbc247c1885610bc2e585cd126626b44e844f7885a10bc4cb93a3136507ae48b80bf03aa00a400e80cb04721674bbb842d085e13dc4eb89ff01b203ec3e087e32d3207ac0de89a1274627b227bc917017e08e42ce97770fca13dc34b89db134a03640dd83e126b11f9634b896889ef10bc21693a3122e02fc11c97770fca13dc1fc89db13e2036407d87bf10d24e5424f89ce89ef245c05f97771e7213dc7ed82d925923fcc1d383a905224bdcb8e96688fcb02fcbc08697130913de05f859d2cd64e0c4f689ff0fca13dab35c9f30d2e27eab33d667053e59aabc7c21b0839245e48d8697122d5e360aa852caf175e2c4fc879713f95e2e3c8879313e55dee30885ff085210bc296977b0a555e1600e8029019e5e12bc3d78713f54f9e0158429003a10bc296852b0dd205923f2c2390fca1f8c3e288a5283a4f9c4ea57898eda164abc3c5a313e15e16214842d20665e0e4e38697139d5e0613683f31fb55dfe4f5899f07ca577abbed77d0b5216bc4f5577d92b616844ac577b82c21bb2b20c5632c815de6215842f135b05d42a749a98df657ca4d3c9ad134e26a2bbbc6ad2eed269e34a89a6aeef10ac21680f109d55dd6112821d04015dce10f82e8a46f0b2c91b5771838e502291cc0f124713a261e783c90eda3a245c241538496054c100566187461bf4203836b06d208c40bd96610f0d5dbe1278200a7db0e949f650f7a1ee2f82aedc39f2bb55db6bb6833720ed5db6bb690650642414abb6c31f06724342bb5cba114f215945cd5769aed215a42b18a9eaed331242b38a94a637170c81950f7963221045f3502d847a168c98d4fe1a05a3f8401e90f6a05b00ec021902c8c9b193437d94b8974f0e241bb8ba6aecf0e445cc576586620ca48e75763868e0ee2654d757150d2d165a28ca8a9d317eca74576182624942bafc1792e855d763be87710e795d6e31386250c3643f2bacd1170e2a4462b95c79f2e555d5e6008391174505461258151036159e620480e9016a08d28b3d1672cf15d565f08a810ace2f92ba9c6fb0e0e0ed2ba8c2b705661a2c1e6574f8c9a1bec236574da0c60c7c867554d99a615646674a5baa9a296aba5c567150d44ee389913aae931adc1805747a1c21c4c87154e78c5a539aba2c1752e871bec2a85741847a168c2ef573f8c8e5ceab9ec383184d4dc633087970aca4dc2b9dc1732b414d069a0813cabb31c1caec5739832653b2a60c055298154eea9d94a0a9830a54a6057378522430ab61c4df235d54e6344858909791a3605b868d056d1fb6b618854816302c427184b88d231624b3e411f823e1fb2008c5370c6e108c38986b52a720044005845310aa1e9c42888b711721fc434886d8aa47548c26f8443002a005ca6f8468aa731ad431b86230a6e1c4c284887510e61ea44689538add7137c234569380ae11e429b96eb0a0d41b61928337067641b283bd07706460cd48b95077a11a0c7483b54a78dfa5a4a0f5c1bb07ca07aa916c79f24590f76291820087a7529c1e983dd16794f4e2e993d2ae6b1b2c189553385be4a82105c24d040103fe16c9533112903e607c820b01fd1c963c888391076237c464968f0e490886110822f035d5cce11283ccaa3f1e3c0de85a92a3d51f606c947ca6cb03649b28d88ae630a5414c8724abef1d2cafb572f850e0a143019440adf71e7cb7d5619856602bcb0c528d872a4a32404c80910495cb61cd95568f071de43c1877126264a72b95c3a32c0f1bf439e545d8aca17829ebd3d728b924c6301860b0622581a497c931125e00b2b94d7290fae2b9ab94c38b072e2a5ab57c11d2d5d571eae38234ae4f1a5c69b5725859e3f62b91c3ef07aa32caad4c3952b51339e585839319cd5c8634c869b1b015c7e30185fb0ce15c7630385ff0ce15c6e30486010ce15c662fc846aae2f4c949ee9556ae2b1bf49cc5713a7c207f2b88c4df29915c3e31c86669cab10142038341061537e66fc8e54ae1b174c2ea848b039d5c2e2e785d5020e126427e57099cb65c1e29b94a09da702ac931450b8c56142cb2b4df99da60b24ac78df8ae0b071c12885bd04015c0e37d854cae031b9c3718616adff10243558786839f191423241cb839e072ab68c0452da15bf612581aea77b1e9c22644118eba4ef420856fb87462e12b7cc5cb16cd5bde0e88751079948b61d6922c8397072c01656f5875606cab79c3ab0e7112d6286956f2866153c3bb8703044a486c30b84b50b355bc6113859aa74707449d156ef8a363c223a4c7490e9a185ab76c50d1a695baea6a844ea6af18a49ab56e985b24f72001c5cd0b92000ab73d6c103be219444e85b4ad975b2cb6956e58ffa222a341c50d1a4102962e685c9014a1a0c2574d538b9a17242e585c71aba115c6a956b5894e5ad42d953878f3a4e1ab71c0ad24c5))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb43ae831511e604fc41981170afd17d610485748bd70cd4a49411f8412047c2bac9c113d21a544f1453fa0de0cd4838411f8a7e047c0ea82090aea269c96483f90c2200ac00e8a01245a0ea41d18945130a059418793028aeb0fc440889cf0abe26f40ec84f30182246a29fc11f041200ac0118029003a14ec415888f098a16ec4e589cf138614fc36985270dd225fc2548139125e48b412b89a727da262c2a0c37311e112a6215842f095114fe2dd81d5005610a400e842f0a6212b44d392c9245a0ea40b244ad83aa4bda254d0810a6e421208fc2090b3a10b42178575023e27844ee823d2746266c4f4874526a21e341f293fd105204d4475930b0da61d7208fc5751162047c41581d98052183421781d90a6e3f8c1f682bd03d60adc80041d9805218342158fdf057a0fb42a08ffe823f254c08f82c903b1112e8ee853723ad0766215842d085e440429b910a823f07742ab842b023e14dc0ec85270592416a0ecc537085210ac0ec82c921e90766050842b007a131421a88431092213c45b84ad0bd617cc0ec82c92211076696983f70db1047e215842f12da149c08f82c92205047e0ee81d90aae08f429f83f9085210bc08f82c921f1047e05085cb083e10bc01e84c5086a210c424884f116e12b425485eb0be617d422584d90db20ff4791811e92db077421782c920bd254e2ab853b0142223c01e84c5086a210c42796ac911f10a4215842f111d22c6214842b085a10bc4f593a3133e27144fd83e50a7620ac262888fa36214dc8d6486b87da4d12415c42b085e407429b902090230fc41f48a01128a16064c286e902b60eac1a745758aea2dd229dc42b085a10bc8dd853723850d5624f840127a21a8c06f886b09b6223c29d857c841310ac21785552be6153c4d497790ede08743ed8811135210ac217854f045a10b4af9877d09d6276411287770b3627bc377816713220d5440f8835104e21bc419859d1402272c9e88743093e25dc2c081eb04121e3c20a48258486517c5004811885610bc2aa89a92ef257cc3b7854f043a1f6c116842d0efa13ac11287770b3618440158023005200744088567127224cc415891d03fa50c44978527061e2094490482baef2159c215842f0a9e08b421695f30efa13ac49982250eee166c49c86ef02ce26441aa881f106a209c11e81bd280a25cc48f4811902257cc377842b085e15544d497790ede153c10e87db02ce26441aa881f106a209c116842d0efa13ac11287770b3624f44f589d51056256c11b81bd12e650144ba482b8c2200ac21681fd28622714293830f1306209624f917922d60cdc8634811abe61bbc215842f0aaa26a4bbc876f0a9e08743ed816713220d5441183ff045a10b43be84eb044a1ddc2cd88110b8225644aa89610b921d0c3c488b10d3e2572410c5c112a52046af9876f085610bc2a7821d0dde15544d497790fb6059c4c88355103e20d44138225085a1ddc2cd822d0efa2044215842d09d600ac0118029003a24bc4e189bf046e06f44b9940512d92046af9876f085610bc2a7821d0dde15544d497790fb6059c4c88355103e20d44128811104220ac413886f1066208c1ff822d085a1df427582250eee166c2ce896f1272251495c893292df10ac21684eb085e166c11b897312de4e0c3c49351274e274c9f7899ca74f17249e8874311621a844eb538393b64f444f84973aa2e07aa4b7c97912de25cc95cc49f25712646215842f0aaa26444c5869513291f6e1b887da91eb1bf439c41e9847606f40f448f18b3a55cc9be88f111ea208c41f940711ce27842e08956a6fb1d0c3c7875ca60725844f4813920dd45f649c855b13d545de30885ff0c1a181c49a89dd13d21d0ca1650c9885610bc8be853722ed41c6215842f219214dc862506f885610bc838853720dd4bde2ce8429085e254c4e189cf0a6208ec0de92f5026a4fa2973c22b0f0d444616690eca133010c31684c12a4256ba83bc10f05e9410631695b89f731bf41b44fb5909e210ca07498982b614c24b1c1c50791248e08792f68fb7107449146f193f616944f54675866e0cd484c44f789ee477c26590308c2b5aac37644f7898613da2a0c1eb056d13de26890408817102c2ff84290c0e10ac27b86731f590d9e181836906ce1ddcb9944f7881617fc30384f70c2a150433986752ce6258a33ac9630aef0a7c14c90aa8a83102c4b185412ce913de20589630aee13dc2a08fbd053a3d9a2a0c40b0bfe181c33944f788563ed4205842f0aaa26c47dc854109ee3e4c1cd839d073e269c49689bb04821e549d34577881610ac2178555136213dc21485770cea0e6c1ce839f134e24b44dd824102d61e54378841510721f6c46f89372bf21c8233ac40b0aee258c2ff860721ba0a7c33991a48aef258c2ff860705360a84339911689ef102c4be8611005610b42179077221a444433a8989061e432c17c84f70aee445487690cb06423c3c29391188ceb102c83b92e712fa19d4981838712c54c0e20589a7250e24b41c689628ceb43748768963260617fc30381eb134e4c8c1d190ab0cea0a6488b530392fa0fac4de52e79ece41de205897d04da258a470c62511c1400e350869f12da5ddc4df45b98eee1db439c440b885610a424d80290c1a00742dc840b056e1cfc801440b83d6102cbbb8655085210b417a84f3021a) (ReplayFast.packedGroup 6 0x464c8699099231d008e00984db27ce136c25480131af2269c01185610abe26ec500895f09e627f448c92111395008e0098d79134e00ac0118029003a250c4a2891d0aba24b4279893f1206484449744db80265dec0098429085e519449e852b09b6157c4d3853b136d136e0099771085210bc29594670e8a1b4c49e89eb130627ec3a1942d0de22712225c013085210bc2eb852b0da614fc26d85410ab6112c9f386e92ee22514490917d0b421e3429d89a704920faca05937c8a8314fc26d8013085e10a429586d30c2217fc3068607126a159c4f393e70dd25dc44f4898113ba16848bb89a70a77093c3cf8429085614ea29fc6110bfe183430385570aca24d226dc9b10ab624b2256c5270e7112a649e856113f1112e2ac855b1285107e1f8951e802741b40094411849607f4200c2250361039e07384ea83b310a421781d880275e0c06d801287f70fc4132d22d134d047e1fd840103d625d206ec69f0d422754bbb897481b710a4215842f01b60374265902f0a6e40aa06ec429085610b4217844a81b71344261842b085a10bc81c8537207d004e2ba89a92ef2004c06e88210056008c014801d01b624ba06ec42b2be610b4217854f044a1ddc2cd81d50b865de40158023005200744978991046e10acaf9877d085a10bc2a7822d09d608943bb859b07fe26a44e589c3137e273c2b485c9037a1e243a189af09e6271c485900301b2233a06dc9c50ace272a009c42b0aea57cc3be842d085e153c11684eb044a1ddc2cd899107fe059cbbc89a90aaa047c2ce841f0852036cbc5853f0a8208dc06e89f913de2764ba0849f11463f84446801281bb0754216842f0b360bdc2b389d513e61a7c1e693c481b715d4bbc80db095a57cc3b7842b085e153c3be842d045a13ac11287770b3626441ff86ef135212a42b4841109e64a0c4ac895512ba258448285c9093e1e2c34f874301b222cc437939481b715d408f82f701ba57cc215842f0a9e089421687770b36059c4c89779135215542ce826501b627c434a89ec84cb10acaf9877d085a10bc2a7822d09d6275c34a89da81b708dc1ff841f085210b424f80db1fc213cc0098893112e21b441f93cf04ca15a41c2897312d50996500869513f9037621595f30efa10b4217854f045a13ac11287770b3626441ff86ef2ef226a42ce8943127224cc49f87910d3e4b741e6892481b710a4216849f1fc206f42e4841f0026224c44b886d107e1ec49e780d9120e24644848972802706f413288db0afa1d8c08e949509b621f406d80dd00251506132841f085210b449e8943127224cc3e08793047a06f424f97411fc2228c44687ab0afa036c06e811d0f4a525229fc42b2be61df4216842f0a9e08b427582250eee166c4c883ff0dde5de44d4859d0a7e24f44a1893912661f043c9849f128a1d0c9e1883d11661a8c48f81eb04920dfc20a453f885610bc2a782252be61ddc4c882f70a7e159c4ad854113060be41e6899e8a83087411294308a7f10acaf9877d085a10bc2a7822d09d608943bb859b135216744fc89ef13b22094451888d27520f344d144ad8b822472254c5c112bd10462e0895087b30b347bb428d856e3ce2104c3eb2689047e2ce86110bfe18343038209023e12a44ab89e90b8216fc4f089dd0f1a1d0c14689e72c3e159c49a824b02aa07f4985822525a2071436986ed0362024c4cd8371074e24444d3824707b21042146c9c10b8227844f486110bfe18342148607085e1d144c084ad0a62055449a931d0c2200ac01184290c0e10b40f589a712e25bec4c6830f051a259c1399129225613147f744ad8e8a26042e089e10b7e27a42ce86110bfe1834214860708561b4c256893522ee15944d389b10f3e093c29dc41d0e66248c24d44ad8a4e1b4c3a289810b7e2774125922d27da269c4c683eb0a8112a625689cf023e12a4256857f0a7614fc4ad83550ab2257a29fc11f095212b42bf853b030605542fa930b13961ba429f897e8aff00ac0118029003a27142ad892e8a77167429d895b0ab2257c9169345134d14ee2ce824b0b7e05544e289c3261607f43c687430da607143ae8999250a23aa256c11f095214ec25685f50fca156c30885ff1022250c500815504964c2c0fe86ed044a07140d8857f1345204608f84a90a7612b43a2853f124226140aa824b245a07f44d381c507b225ea29fc7450c2200ac29f830f2df6269c1f5894502aa092c9f6453fa0e214fc19b852721911f964fc89fb0e8a0fd44c1474582c21ba498545f58c2217fc38585610ab224f44fd8155049607f49858225038a1bb40d8899f0aff0e9c1ec89a6895b256c2ac855b12be24741aa8960895317043f24355885210bc91689a707d6252c0ecc6e91311047e08f85f50ac215742bf81d9125a0d544de83f707e225f44d383a7259107660ec8355823e17d4415888f007a14ec2ae8435109a1f542bf85610e161674308802b004600a400e85bb125e273c4e18789037a12a4293815b095a25fc4d386d7259243241d0920e83b315fc08f85f50ac20d540ec81dd018a00ac0118029003a25fc49789cf02b60fc4985906f134e0d0c964435587d20fdc0f584f309da273c2ce85bb12f2246c4ed89f1047206f41aa457f823e17d42bf853b018a076229dc53b10561314447457f8ab22712254c7430c2217fc98584a90da6)) (q (ReplayFast.packedGroup 6 0x63408b856d11061e9c43994da930b03ac07789389307554c18949818c5e1ccc933475183a21d44aa983cd0d1a081c9d1497fac1a31542d28c6c92fb2ccc2d48c6c92f702fc90e4979acf60dba4bbc6fb0e7125d63a185a9081d22c60de88b092e708e405f935892e31e5c35849598b5225624b7c50d0a9d1f8e3f1969892db249c0d7496b80d63c7a4b4c66d0cd6185a4b3c797271525968e384c723a12586188831692bf22bc41f968c92bb43cc19390c092b703bc0164959837a4d547aa88e692af091c9a349558002002c09f46098c12191c322806f0059254e2dd85e7043a4d6a440c23f00f24d9c4404649806654620a8c6492d11004e009815092a3004cb80494f80265b423a4c0130e9112d600984b48397004c0e5494d80265c4a0aec01302b9252e00993e29293004c9f0494780265a5a0a5c0130295251600996469287004cb1c49418026363249fc01319fd038600980e0927b004c9dd49398026509a49bc013251124d600991e69267004c9fa48ff802623fa497c013254924b60099218924f004c90b49258026486a016c0130059185e0098616924709b4366d56118b1161636685850a29248600992490d165c0248fc4cb09a2451a48ed07b0526415248dd1231f0a3d6248ccff10526405a488c22925cd23c62fe88f08fbb0fc43ee4759872a1d62485c79f2cc11e16121945c8f071e143c1490984864dc245ac2571169241e0b892e88f371e6cae749058912548a481c1251ca903b6009802701d901662e48058919f0ffc46748f18c0a584a46dc5a92bbd22d681d95e491670a7c93b445b81de116a458c5a9283d20464088fda912f131c7d7488f84d6099c4474893849e4f7a447c3a31f71223685b8f2890db0a54855460f8cbe1ac2300c26b04ce576430986010c1e182498b8fb9128120b60ba8086905744d414991a4904b19749bd40fd81b203f2410d6672cd23cd240ecff11fb20a4479d48118526409a013c2691e72009c13487e5821a3ce23f0d1d321de0c948b747dd8b524df23edc5ad26891f663d092828f83087420e47b1832a1f643ee87e30f8a48323d2d14521e60a447d347638d4e0ba207ec79501f91d6632f86a28e8b09449b64355846e4d442d7882f27fa22ac0c783548de31ddc3b7978f0799001e35b80070db91af61e683c90d1656f2351c2490d3e12a230ac2d905d91846550860d8d2e2a8a303c1fb0bff02b49d045f59a2e2d7c2d48d0a8b0318e431082930cd115d602085748aff1be4329457d8082045c2bad2cd0871150647d8c388a7f012404c440f8f1e55c4207453b8f3603f229cc3eb16e1136e2e186b889531e64abb44a5894a3e6423d91b6894b11d42398fa4889701e407e442f8482249c49b442d8c5210e2009c01312c910ae1d682f488531e7c205c25908390fee3cf8b84877b1bf41b643558f1a177219ed19920290be682291e3099640da161cfed0585099612781c51d1107b6439949483d72344b2b4013821e004a0ecc7911325047e12393d681bb0e341cc8c588027004c20540db847a1af2015c4a507f900a637995bb2e921c82011c76d083900760e2976e802700ac214801d085610b4217801300461554af9854f13525de43b78777043a179c2c9852b0a5a036c0b2834713a200a43ed9193083a0fbc4d340298052008cbbc89a9128a159c50040db8026008c4d4977a805310ac21780230a9e087400995f30ede179c4fd8013085e10a401197790856153c10e95f30ede179c49e89a913f214ac2aa852d234204d4369842d0eee164c11287892ef627444ad8237079a5dfa011c0130046036c25496ab13e6036c009802309525aac4fd81d91306047c014895b0896172c308802b085a10bc06e878b03d64e8c2c9899f06221d0497e898f0dea22d20f5c0db0026008c25496ab13f61e2c06e802912b607644c183f7085e10a429586d3023e112c2e589d113d606f43a192d711e623ac41985390fe5036e01180130c2217fc214842f01b614ac296815b0dd9036e0148023002618440158429085a10bc06d852b0a5a07644a386d3026a252c4b0835503da07ac4d3894926460eb4a53894d061e0dd41399137224a44c4899912f2132428a0f6c42d085e0924af18387107255cc40e8959067a4e8c17b894f25fa0be44a640db8046036c1fd922d134e0fa42c0802281b7036c009842f085214ac369852d026a07b42d181bd0eb21f8c452823d258627fa0f6c5a3047a1e34aef40db804607b406d879b04c907b6009961481b7036c0ec802281b7112c0118013085210b4217852d026a036c9d194090b26136c76481b90e8216bc97e8985134a265417c816d0dea25a41de83752bba20b206dc23d089627c40f680bb01b6270a26dc1350da610b421793a32812164c76481b90e824bf43ac87e10fce20a4479875d130a2694a098994889700a40118013085210b421789570a5614b4369813502b6260422589e1047a12a44f485af0f1a0fdcaef89dd2746266c76493fd25fa0be44c644a9804610bc00984290a5a056c29586110bfe1bb2225c42f002610a4296815b0a5618442ff86148053008c0098429085e5e32011c0130896008c4f0802928ca5dea014c0130896008c4f08d79134e183430385ff0c2224d40158429003a10b421789570a5614b49f3816513ce0d1c1a2839713d20fc48c4918d22c6) (q (ReplayFast.packedGroup 6 0x53043da87b90f4e1f444f1863508ca385a6e7d31106dd372e04d8daf25a6371a223c09b0b9e174c2ea8c5f088e319a6c2c5d30ba2368caaf8dba98db3a44aa48e6a953b3bcc6e385c529b127be23789bf1cb627cc6d9847f1dbd279e4f38e5a8b8b00d42e29456937f11bc23e89ee8b8b4abc386411ba4ea1c3204dc1e11bf2046c2e2809b137e0cd478549bf813626fc16682c11bc23b4c74048bd83c2148c6fc409b823626fc72885c52bce026c7268e5b03c237e42918e4108fa187c78f80410872210c3d389e31d41171608d8c6d062a17144c08e928b8b046c0f08df90a46149c2ea89bf299231b404d88bd1c02388c70b8e1f1c12384c23880430c5a10e442187a713c6171470249bf823607846fc89bf1b56366419a89e98a4e36524dfc11b03c237e44df89e90a4e3b3c72883352b3927a64df8e5b0906046caf38299134607846fc85270a46567432487bd109a23b472083351d8526fe08d8c6d117a0c544df89811c6926fe08d8c6d0e660c540f08df90462173c2e98223137e27a429381af124527a608d81e11bf2149c4df8c6d02361ccc11885cf0ba6088c0d79166937f046c0f08df90a4e3b3c19a8e228e2307846fc85231dd5046e08d85799cbe09ee1658eda8237046c767811b0af222f47468e3d0676383c6e58c6d062a07846fc85d504f6011ca6481a91d3a3b1c0fd85251bc23b0c01d847128ae210c3d389e31cce1716030954884f7046c71e833b1c1e07846fc827b0a4a3b0a13dc11b1c7a0cec70785791b5611fc999884d0f7a17140c18843244618ac45e8e8d18da173c2e9871106a20d6473389e900aa09ec8b394f305a60e8ca464711823638f419d8e0f0af236ac23f9333109a1ef42e28183117a3a34092862b18da0c54a08830f075e181438882871cce27a402a926529e51c463bd822b079e07846fc82ab05d65b5c1668de08b8b38f445e8e8d18da0c543bd822b0e1a1714733470d806a015414880828af322f47468e3d0676383c0928c6d062a07846fc8e5b03b60c646f081fb2c0214940d48ecf1d8636ac389933327ee15e208dcdcb0d6a31b445e831503c237e419b83391c6a38040928ea51c8218a408d8e5b03b6373c0fd96011ca206a43898d99266621243ab959082370cdc7528e410672380445e8e3518da394438888430f4e1c34716864706b24bc408d47118c5222f471a8c6d062a07846fc85d52666366402394c903523a7472281fb08e2373c01e84388e1b0cdc7288dcb1d4a39042ea811b2992391423889e282370cdc6cc8dcb1d4a390419c8e01117a38d463683150ef608ac4df933310861e9c08d8e2d0b8b0d649728a9d2821046e6cc847f13cd04666c286b503c217143868ded00ae15c4284844f0ada01fc3888119023603641238e6e9d4b0cdc19c8e891c01372e04d8e4d1e4a0cdc766409b83c237e428085190a36026a636cdcb18da3afc75283371c7537a601282b898db364463648bd917a0c8418f831d1cbe07846f48df89e3f07846fc8f0b8a4e567245ec2f71d2622f2750c67f1c8922f617b88bc9d2b0054a014e8983c214946fc48bd9d1222f471e4e899b22383a72ac2ad079d37b672685370e1937a62938e009b970dc46368d911b96364472f832d1c79372e19883291db536460f085271bf136368098eb49a2f0c9c997497d92fa16bc2d08b3099ff33fc02080371b2933fe70980331b5d2c0658088c098db31b467f8e0d0652383a67fc32f066a3a92636ce3b1c020cac71e4b699c9a53e4700400786a6001a58ec18f25f1280608794b293ff14dc4f194d5292927f64fe838d070e2b024feca7f07122f024e5c2330462088c11589ca82cb011c0b248bd917a3b6c18e8ea093f7191c33949f9863254da4f9c5d30baa073a4f8c7330ced27bea4d85d30baa3bac76f84832aaa36ba4f6c5a1163927ae020934093d3399c1488daa93cf278c2328e4493c714dc93c47c18352027204dc5d10ba6026caaf87c11c3d278629b8d0288cb174c2ea864508c9276635a86b713b23932232c48f08c927762e985d11d2a557c78549db8e1619da4ecd58d1c69275e012851493ab19743308b2293a7045475049d18ab6159468449cf821a0bba4e5ceb51b7e062c71149c7a08218b49d795c8938b06340c78da684e309c4adf82991b31270e01f965e93835ca466b8ac3072230ea4dfcecf1ca20cdc79649bd948e168451f49bb8462088c39981b0936f0414022950f013126c600f809883c307842ce82230456563c10141e183c2173c2e889af1a8234d42d48b6a935f269c5b885a116d126a61d693b0934f168c2d78d3a934b25fc62d47c19e4a0cec726409b813638ac70083251c11026e04d8ea10646397a0f0c7c10ba217540f084b68f83173c2ea95470f81268e02a80570ed5267e4be8c72933b0054a87498980ae26224cdc6b50d6e2666773958d1d211f0626984c71bd907862fd86030ba21754acd92a909721f0400b801f08864afc23781e109a637a46fe8df10c46125472d80111be907863e085290b3a08ac11181ff0462173c2e984d31bd237d46e58df1296a14dc0d78d912b0207823e0c4cd09a63792378c5ab11f50b0e16191211fe60afc852436b87361bc4b0b836b0eda1f024cac04527e1264e049815b2de926462d595d0931f4f74992498d93162bc42ac8aea9317156c98a49898a6e) (ReplayFast.packedGroup 6 0x26c0f08df91c5a393431a87cd0f9e1e9c43987b7110a530408c85231cbd127e4ec9620835b120470b411b813607846fc8e410c3e120499f8e4d0a32563472f8d171c6901fe03f8b071ca20434332407f835a01fc08d42719b3236bc0218dca8237366404d81e11bf2046c369862b046607b46d7804328ae539c4218849102e22dc115851b1b761ad4b2b8dcb04e20d046d58da307c6389a138c70b1b32026c11885cf0ba6248c95d849f0ab209c4599449f8136174c597827187f236aa115cd990da608cc0f68daf0086515c42488b71086205c4268d831b2a14c42808d850d6e345c6e580591dad07b66cc809b03c237e429285171b2a36ec01f86b5022e07b428485371b66572cb868e5b06321c4c13887f683db026c0f08df90b9e174443e87d516ea494a08dc1e11bf2371c29385231b2a36bc67f811b08e227ba08dcd9903c237e46e385191b76045c04d945729ce210c42688170faa050408d81ed0e6620520f6ce5b04e2579a08dc1e11bf214646dd809b068636ac6d183e10d7e0c0203fc2331cda06b403f811b102a07b411583470af108ae119807f102a23643bd85d30456127c57c818d1c560d0c6b78e0f079a0f8c65b449f846601fc40a88d9013607846fc849f19fe272c72f8e011c8214641a1818d0f95272e3bd85cf0456272c0c6855b1c560d0c6bf8e0f079a0f8c65e49cb83c237e43bd822b13a614641a18b0f15320f341f18abc893f026c0f08df90a2e148c7928e5f1c56045c29b8035031a279a0f6c2331cda06b403f811b102a026c0f08df903da158424f89cb0a2e148c7928e5f1c56045c29b803513cf04fca6c87cf0f6e1c324e5c1ad0466046c736807f102a07b42b0849f11b2156404d81e11bf233fc4e58e5f1c02390428c83430f971f2c7268ded16d24be43e6861f0f4e279a4e5c1e11bf21dec2e7822b13a614641a18b0915320f341f18ab8893f07846fc851b068e14947928e5f0a6e2a720f6c23300fe205446c877b0b9e174c11581ed15ea063424f8341068e058476d83cd2ac62de224fc77b0b9e174c1158e2b068635a470783cd07c632d20f6c23300fe205446c809b03c237e42e785d30ba217542b38af315d607b429285170a463c94a1c8e5f1c56045c24f8035027e3c5c3e68905092a1e9cb848f0683db08cc03f881511b2026c0f08df9139633fc55b8e5f0a320d0c7268b691c6a07b43e64ab783c237e43bd85d30456274c28c834315f60f3455b83e31533026c7618ecd1c1e18b499f49d381363bcc71585310c5a4be4ac689d293971dec2e9822b06820d1c0b08edb079a29b41f08ab691b308c41119652902b026c0f08df90462173c2e982230ba23164ab08183035e04d428d92bb0a4e149472f8f25153a14dc6328c67165e0b2c3c981bd2059046e2e985cf0236026c0d68e6d00fe3164ab082312576205208dc1ad1cda046c0b088158b9e0784ac18df88237046c40a85cf00fe174c1188223035e1b4c29888d91c1a459a46cc09b1c023934019818d022e2da43e687d310e6235c284954f0a6e3914b868e5a902b1b4c0f08df90a3656341a6453d9c6a3804720818d1a2d09ee2fe8670823701fc119809b03c237e42e985d10bda1acc4ec86b70d6a15c440a818d1bc2046c28a851702264be44cd411b8ae220540c680350da639cc77d8531087a4c4472d829f29a501fe119809b0ef61dcc115877f00fe0e7c13d86d302361cdc2f686b313b21adc35a866b0ae220540c68de10a7a3a5c739826b2a5a3bbc4b480211caa0c4a29ec5d30ba2563428a853d1cc520562e985d12a0115c60f08df90a360d0474b427b80fe09ec399857884f71dcc3bf94ce823701fc1d4870b0ee61dfc3698737092a08cc04d965d1c8200d431586dd11b21ff413782911cd60bd430a8e85021a0afc6f2407f8e1608cc04d81e11bf2174c08d86550e66361c01a849504f618ac40a899b0dba234446b88d90f4e1f4c3dd88890ffa09bc14884d700ae272c03f8e130a363b9c2b885370322114c2b58c69258618ec9b448158e161ccc13d803501364b4c35b86b505963b34ac68e8c80ff026c0f085cf0baa06344aa8a99153e2a8440a807e9b0f08cc04d8e5f13b2361c700965d1d1239026c3c9d90466026cb1084951c81046e11987730efe1cdc78f818d03c237e428c8e5b0136046c2918e411c9a3c7c30f933e95a327cc54a4ac187560ea4662855b158127ce04d85cf0ba6311c2ad8c489397060c1d6807f01ea0bd24e2cc490ab23162119c5cf0baa11bc27a41ad846608c43b985cf0ba6088c115877f1b4e363409a81ad138a11bc75a901308f21cf44f98eac938b088c1188d8d026a06b46d38e3b03c237e411985d30456381475a89cb138a146408d8ad11d6627cc6c34e05844608c46c68da71c7608cc1158e05138a3ad270bc29f29cd381601a809b1c0a3aa470b87b90fa238b4a7c8eb29c5b078428b8df89c2f00d43868e6529da383614f8e09892a396a702c09b03c237e4316933f1d661464ac68ebf1a2e3a2a6c6c2330462088c1158e0d1b1a3ad26f0c035052251b208dc09b1cb6579c08d857a9b1b08c411181b503c237e428d8eb31c76369c01a809b0b9e174c2e885270a4a272c75f8ea908de1ad4969956102c2170a68bc6291a2d272e11982310ee6173c2e9822304561dfc39c8d8c8f6b064c4e544658136)))) (q (q (ReplayFast.packedGroup 6 0x173c2e9811903da088c72d823122ce3924149804328ae29740048849021e4c3c2988f17116e567428094cd13b908c62ea85d103da12e400f80172ace01fa111c5d30b9e04640f68465202507b608c802b08e2046c07e807f03da12640158471023603f408c81ed044608c416b81b106e2026c0f085d3188e0e9c47d8cc485af00ac238809b0ba611940ad8c4683db060c03f8e5b03da56740ed81a906321c6c16b43199d6256ac6ee42d7813657d20f6c02b0c3e0c64238809b00724be4a9e8842823300ac238811b00fe026c2e981ed04de311c049811883db00ac238807f01361dcc2e9877f03da1ce439e84990dd2311a0f6c02b08e2046c07e809b0ba6111c0f68c3d07462e7c61682d718160bac08ccc690232289216bc27305ad07b61b881e111f5046e04d81e10ee6173c2e9877f0baa31746a58cfb02361ba439c8371075223ec66d411b8ba617542e78d4b0136317403f81e10462088c6a781ed0f26024c5248be902b6091c0d885df074e22bc66d883f251903f62e785d309b2046c26b9439005611c429e807f0462173c2e982230a76359c6818093149e520c03f80710b9e174c1b883a701fa338229dc02b08e214f403f80710462174c1118cef012628f40ad81b106e20e9c29d8cce8a7b026c2e98c5089af046c04d85d309ae09bc62844d78136174c628844780fe1dcc3bf86e914021cda137c2310446521208dc4c30057046c01541ed8b9e174c2ea81ed1a95046e03f85cf0baa125c438402b9dd600ac03f809b03c21dcc2e9877f0baa046c23795551dbe09bc22385570ac6159462c8a9b0e720eb41b888fb187909be08d807f08de00ac13784d707564d8a26bc11b137e396c224c46f0ced09be11887730b9e174c111877f0e72520c809411b80561dcc2e785d30efe046c13790130e720e7c224877300561dfc2e985cf023609bc809873700fe52c42ea95551dbe174468185371dce1454251c6050bfa19ca224c37103c2174c47d8ac0873f026c568427198921564623426f80563bcc13787131cb6046c4ed426f8056026c118877304461dfc13787392bea06c2137c02b023608ac0c1807f1de6266c04d8371035214c47098501133209c462c83ad04de30e2138c02b00fe06a429885011332384c1b8811b0456060c779899b013608c41119485074e3324137c271022a026c0f088d111ae205c3e98301027a0f5cae8422b81361dcc2e7877f1a2a5bcc624411b8456060c08d802b1de6266c04d826f0ae6221446982718dba18ac720426f80563bcc03f87130932396a115c11b00563bcc4cd807f00e2026c3b985cf0ba61dfc2ea822b18be352c57785611aae1ce439b839f07520dc432a94c91aaa2fac9af8cdd1dbe39ac3cc8241082a114441c8855100e22dc152862b0db908ae08d802b1de6266c03f809b0ee6173c3bf85d10baa12642488e5b0e6e3b7c30e871313ea08ac6b9867b094612dc771422b88461b7446888d70fde2224224856a823700ac03f87730efe046c24c8736823701fc24c811a83db174c2ea898c823700ac779899b0136174c2ea8e5b0c3a1c4c36e88d30f5227e408d81ed13162bc20f6c02b1de6396c389807f0b9e174c08c810f1419046603f807103c2046208dc07f0b9e175404984fa823303644ab402b805604640f08df90462088c29381b0805704640c181e11bf2146445e8ee700fe026c0d48e411c26045c01f88c10fa21fe40f688bd00fe3bac08c81a91c26390404d818303c237e428c8ee7022e23043e68873007e097c1158de52b563b8c21385d30baa532476f85371122141c748834318ba046c0154119917a01fc2e785d31dd6046480984990ba6173c45e82711dd60464809846f1c8207846fc85271c2600fc28c8ee7022e026c72d95e70632188414989c304de5274ab087f50ac20d0c43994951d21046645e81e11bf209c42938e130e660462138c711117a3aa42e785d304e2404c2328e5b2bce0a5c8b34465893201fa138c6e9117a07846fc85191dce01fc04d87730b9e174c3bf85d52b6e316439e94c91dbe14dc54d8c670aca12644f9422b917a343a0f6ce5b2bce0a4c46a411b80a61c440f08df90a3222f4773807f0baa532476f889100b631b208cc8bd1dd6396c4df83192bce026c38589c31c8101fe0f08df9023601fc0f68dae80ff046c6df807f03c237e421881191b8e1c5c138851b0455046608c8043023601fc6df8233013607846fc85191b76515c42687d50c6a27a20f6c523023636fc11981ed1b8d09c608d8dc7046636ec35a827082371dfc03f83710ee6046c39c8231044606d408c829b013607846fc85cf0ba611940c982332026539c26b8ef30a4a38ac34e8e0889af01fc08c89a328dd119608d807f02320a6c01a8371013607846fc8f2d046618aca73826f1dd61fec29287d30f6a388c4aa946e823707846fc82330a4601fc08c829b0136539c77581e11bf2146403f8119053600d404d82331b22148ca73809b1dce046c70987b90fa218d208dd4c12e72135a08cc1e11bf204647008527023238046cc8e51046601fc04d81e11bf2397c4ec87170a4a597472041199b32394411981e11bf204d408c811b0a32563429e8e5e8237366403f8e510326046408d8e5b1c8200cc09a8233013639345b48117267e11943e685ed1bda2b3a08ccd9900663944119807f0326) (ReplayFast.packedGroup 6 0x25a26ecc04b03651e263c987891af9372e05684ea9b8f175431a85308287062c0a14b839dee16bc2d08b829b7f1df43b887389b775d8492e414f829e00b26d9d53f292936be4a387369297031c4a54dab8336369e09489ba9b47286c1bb8a0298bf007c62f446d801211b23f4c1390fd136663cf857898bb115c62e4d95801211aa6c8c0690509363626f84f48ba30b5c2e84d8b927206ba6c3d5032c0133060b8806e97732c646608bb89b0b0b5c1454d8386c2076a6b3d3d30e06185a6abc5af1655353e6a790f508ee43f26a7c47d08e2441a68dc45d0ca5345eae08082935726ac7a34d0f9f8e3ccc0c78f4699ff3f1c79d4ce19f96130c7e64cdd8d3650d2234c15108d11c0638287010c2d336e15c860b0625332e01386ab0d4e2544ae64cc98d12076a662d1a90f0932f6395873103b532d67b39117090243ea636c48308ee3d0262fc025030131766bc84fa97d315049074bc587f22b2a5c3cbc503262e1a38acbe90e2a475438b91cc8e2b1c5438d91ce9817092c0fe4af589be4a9a252c4a515ea46b25f5d0492c2240c25f4d197232a1c4c8c846bd81561af415949178c9e245a5e2cf4f031e3e825c3c18b210d2de67c7963f23212d2e113821f04012bae5bc8aeb16952de61f783ed16c92dd65e5855917892da60fc81f3033515d60c694a90aea213400587bd0c912cbea2283ed07de2c92583c04d29212be60c0819a95eb47042408f9a95e70ceca734af1a32e0cec83c4aef89d613ea067c04d019d2bae1fc8cca95a3187ca294acf8356068c3324ac18356068c0cd4abd867640a255cc0550c7253ea55bc33321e52a7633280ce95330494016436d821204040cd4177ab2e0c340bb836c94bb009c50680ca949319940164a0d924e49aa4fcd76918b127d60e5859693e71d242c949ef865e0ccc88c436d877a0db4321866e8c5718ac01f955893d34ce428449e7924a153a4eed6c70ad52766443856a93a71e043ba873884e309c462c49cb92a2046a4e2c5570ab629fa4e1c3370676420a4dfc33b239d26ee2a0830e93670f1c15c45998e92166215dc3c7057509c613885630aba319a4d7c3ad13471e7c39c499b86460cbc8b24999a1760b1c7f349958b5e16845ae498d839a262e0e4802c92d73e8423a91bc9243012c0cf81a50cca248406681ef073d257e05a84bc92bb101c0b9819a82af257caa240ed828e055c076495784a603940cd49559366257482b493789621d34b7884ea86d70c0c1b549338556554a490c0270cca012c49e80cc91b316ec9ad88d58ede179a460c62d2b9122f607682e8915b0b64346489189be4c82034c06900ca066a438c1310da254a218cc61d2441022e02f808b00ba0c62418c629268512fe19384be902b07bc0cd47d18166066a3e7c24f26691f2eac28cf50d36346a3e0c4bb09721a242cb47b98336252438847b78df61cf23c3c7870f6b1ed40c9818d20a91ed67ae818f1e951e1eb248f6686ff482c5cb8c5906fe2e62004c00912d51dfe00493f08ef700244ca4151801205423b9c00912411dae00496a08e230024a7546dd801259e2009c00900251b2e00495c68d930024b0c46c180125cd234ec0092dfd19fe0048e1a8ccb0024821463580121b222eac0090d81174e004968a8ba300248fe45cf80124dba2bcc0092d5115ce00492568ae30024730454380124c4a2a0c0090d9514f6004942a8a77002449b44d9801250da26bc0091265127e00493f288cb00248ec444780124f321cfc00926090c66004926885af0024977426f801247e211ac009257908ce00492488463002492c422b8012490a111c00924810786004923a83b700243c3419b801208d208dc9470e71046600481ef29d503f6004896b08d1026e0048687124101fe5c389ae8057187c21c40098466002403f8e6d0932396c0158f1b0136046caf381191ca1026e03f81e11bf2388c0ed8df500b3041cabd402b9cda01fc00484991cb6124477f8d8b005601c404d81e11bf2173c2e985d10a02146428d958d1e5a388c74d8041007203f435b8843109a2124b1088170faa22dc38a8059097e22b4a1e8169046e35742a1819a83db043c3e0411b805604d4218937681fb00ac0f08df90a3256347968d171d35002603f811b1402046c03f877f0ee607846fc802b01fa11c4004853703da1464111873906e21c2c24c809b04de08ac1d68540844750bc03f41ed83da01fc24c802b1be200f41118e1f005601fc04d81e11bf21dcc3bf85271e4a08c4385873925a606a435b8571073d08c604d85cf0ba6404c0ad89c4844701fc24c8135044650bc37489bb073d088e0158431106107b6b85807e8237563c07e80090a6e07846fc811b2b3a076c28d8df0823700ac07e8471001214dc0f68e5b013600e442488b702360b3472f8713093d07b672d81e11bf21464af381191c99046e0f08df91be21464ac68dfd299a376207ec0fd00fe19fc72d802b08fa1dac72281198056026c14994e681fb175403f84990b9e21c2004c02b00fe173c2e98471023603f40048d030932173c01584710ba610c43b9877f1cb60464ad5959b03da1cdc2988d67026a1c4c0ed8dfc83db396c01581e103da37e208cce5b005611c40f08df9023207b6af392790f4e210c01c8f0a8233396c3b985cf0ba61dfc39b8f170e26359a004c02b08e2046c07e843100fe)) (q (ReplayFast.packedGroup 6 0x2a842ad8c689f030a0c2bf49b993723e027f7c7d7096d311e6248a950ab6311a484cc5518ae2a5c4848c089f032a5c1c98c3a9e0f58b43638e81825a04a4740830c999331646648b9b0cbe312a664c663294930e67c0964b17c619745f245878b0e14525e5c7d709792ece1ba8ab0954b03741bb8bb294272b9469785611a8527f65098fee8d130e341c3837515491a163428689046a5c7a4dcc38d070e2b0a3ebc68519910e564dc89fd1e0e30e21c5c39507162f2c1cb87d697975d9c5e550038af23612800c3f907da310a6fecdfd19e53ffe092963a9ff344e45f04ff58d161a1c65e4ff187062a427f7c13911b53fb68cc900c9fcf1704b1b4faf80863eba48fc91f1fe93f8626f94df28e13f363ce87369f8f0f04a7a83129eff2efcaf44ce799ce2a1c7bf8bc899cf56a46734fb98c0617ec3394ef79bfa3bdc5714ef38d163bcc15c4ac9807a2b227d7c03b007e3f2a7c2c7770eda1cda7aacf5516d909ee302827a8a27144c4f94bab8b0a08d23f4c7e917552c8691c84fa93ab27545c7866316413e065e78cf70cbe33d27bfc397180121065b68cd51a7a21046a24f7996da197c5b74f7797ca2a042b08bdc9eeb351c66b83f116dd3d665038a450ac228f27abc5330a6216ec28a4f559a8a33544ac8d369e87197c5224f419e820cd418e90749e8345c4191908a9b6f53743e64da78c3e36dc21c4b83843a07f2593c5d7170515d623f85748117007c045401188ee00424a6c0271299269e1f38b26845f08bc6d349578b5a269a478c60b11e10c263a583088f131e443c449378d4a24da494c6c712511026204895693030d0c4c04e8d8d9e3a32796c5cb2801004630e80109e531e449b54f2581ba5d5a791c7072b253c7e1f292129e37092cb4347ff85321ffa78bd25d050657c263fc335066e41f25dfc01725bd297601380ab013e24f452e4bb9aa9a335a4d8c017136126d65dc8be08fd331fc5df459b846e1fa21f5c59b136a0fac1f88b329e1f0cdc19090cc9e170e1c1c68aca9e0f0e4c54a4ce599b216bc5a64caf8c06007c95049b993fa2e6a4dacc3f07ee2d422cdcb8d19ca0fa463945998b36146c2cc46799a6a19e4657493b8b36145c2cc492b937226d449d856312553a865f094e117852f06096819a96873a845e995d117812c4e5898b4286130c241e54bb997722f9a5dfcac306f62aa20e4c1c906d92ede01380e0828f051c0d84b13ac6632921ebcb13176e0fc41eb8bbe96272c945898b149dff3c3c84390ed064645b2459d1cd21da3e8445991bc9df73f94265910c9def157c6964ef387860d32777c9250aa13bae12685bf04053b9e1218ac29dc713442618f42994b32945a683e519b1136629684d90d7116162c285329dbf16ac2d68b569bfb37f42ab856515bd37f66fe8acc9acf359c0ed4edbae76094c034895725413b5e07189389d9f02d425c40c9818e0324016494b82fa252a766c23b08293a961398ea528a115deb3a85772ce53b1e763829b052a4292763cf5f051e3dca761cec31d8e43c414d8fa49d8f0a741508f5e9d874654869829f1f1d3a7674e90d3214a0a5c8784e9d9d3a0a7414791429d7f3d3c834829120ad3ad67d08eb39f4a11dc7cd4eb1a56a3e42756d0dd234a0a7c7c94ea985360a3c7ba4ea5ac623ae2688c28705af53bc16b440f8e86103a4cac1511b29263e4c795d88beb17d44ca8b650b463442750cbd917a616bc58b4e9da25a0a4c8ca4e9b8396165274bd0ef1f460a7c8e84e9385920af48024b299be22ca41f78b369d230f845944b4187aa0fb45a04e8d878a04b41894b2787aa0fb45934bfd879e07244dd83ca857f457c81282bf21dd257e0e5895e95f30e7c57c4bbb978e2ff45dd8b1f0f2a58aa744ccef1d1233da564c0411f890e5606e8395070e0e3c5644395872a31626eec7030ca505e60bc8ddc9a371c0c68d4e8b853a0a3c8a8439587320e54549491992323f62744c55919e53a1687b8bc29d0310140cd437fa4160dfa739d233059648cc16091609ca3394416082cb224139be8a982c121a539b60f084d90a6139861e581d29cbf39841608e5e95a3010c31c829315a139ae7358f59058a3d7a735c2c105963dfa733c92d124e0eda55cc299157139967bc8f649cc73f941659022902320447f94dd99bb22512702c925125a3812730c1051ead397e0828f6e9cb7117c0164e55a1660b148694e51a13e0b148524e4d9f020b047b04dfd8ab633ba5a4c927005a07840d84b3d9bfa2d2459e83e316ad392631f93189c8b0b3c8694e4185960b348054e3d98b22a5c2b38c549c772f049c28bd287b30f6480f4dab880a0f046d54e3585420a6c7f482c7217938b65e98a7f0ab62f42715cbff251e2f32713d00b09a246221c5ca7914fa0e2c5444e239ece0b347a34e1f974a2a2c1c88c049c37445c1508f669c2f0a1cab6828486ff0dfc62c83952e79384e70982c72691384e7ec82c11ff1383eb2a8e0d85960b3cb338f3487a737f41e945498a9214c2704c17f0e0e0c0c1b745858b0a14c2702c6430e112d261ea83ef16913806b918ca507c633626fec3ed07f20f846564df980de25226fac5d50a820d326f8c3e707e60fd45ab4ded8df60602326c64d09d5343e116821f036133fe6878cfe94bb297402281b2938b2a144e28a829bcb02cc15c4ddd8a22153a3a7c74f0e96) (q (ReplayFast.packedGroup 6 0x66628c811e81031e1c91a4035806a0cf4040819905060cfc85e81d98da6076462c8ba114f233245d1879304861e14b2088a70eca552a0ecc38b0da607643278a89150a2a1c1bc865d0e3a29ec6d18a0283b30e2c3278a89150a2a1c541865d0e3a076450182eb14ed193e79285818d2e387a19fd0132c9a27e47b880dd071e09b4761811f16160cac290866120c50a0e0cc8081006a497cb2689f904da42620ccc035033209f65eb80dd15b20e3c54a4199867a00d4040925f202659344fc826d1ee2047c290850d0f0e2b6456a8ad3071e437c2cf8acc823f494490a854d0a9e193cad040818cee00d64f08e4505061c2c19e833f1f26437475691a514fe2f4c5ea8243006a02043cf8e3a810344d45cd877525b65d7439e85790df62ea45e8962328b6400c41380210fbe58b44cd8198806b00d42c080550c7222e445f92230f7609f408f8080867f39145d889e11c8a0cfc1368c470df6341439e433f9c8a48d419e82831eba278472286d300ee06440c68d031a26312451d8d11198e0f9c3cc833f0829340e19e87b50506437c4f08f711c8a156c6818d058f3e5a147614d038eea4b6cbae873d20061bec74a8521236a340a4f0ce4505060cf44e8d25f0c5e19cc3238bb11dee48d432290d70f6a341429089d113c2436a682c6450a425c0a4e8c55b1a0a1a5c4e84ef7a0de0b2c148912c9c8b0a0c92f833d0506331437390991c8a120c23f919d248e0b3480b4e459f2a11f47c892471c89331692f91111dee09b46628f5ca2235164885c56522132fec881c69717fd44061c69234955b440417a879f2e561cf437d8aaca2030bd43cf972b0e7a43de37d8aaa9537155c2b28a9a85070cf414190c989fe2b1685e8ac5219134467b892db1a2143262148394a17b4324754829b053a42f47de50c99ece0a8414a9117215642f631789fa9b470bacb8b4ac59dee2b147b892db1b4634463cf972b05d634426d1cf0b07ea3b0a562c26d070e0e3431786730c8a238c6d184291589368e1c685570a3a5c0c57b869715f50a0e1418bb197aa1a5c5ec4283a1920a0c5d88ba114f2286403c8f6700f22e8c3cb93ad05923e825d8d0c905062ec4a2c8389217a05ae3cf972b0e7a368c37d807902d60cbc7b34bb1867a0ef6a2c8389217a1cbc31786730c8e107410e83bd1761432686490cd974a1a5c5d150c9a8b210a4863c389217b2f2434b8bcc85070cf4bb590bd072a38b453f879f0df60ddc39e8ba90c5e0a0a85ed76b217a42ee85d9458a17b5daca2c862f0abe15941bb8bed175e0a0eb8b9557050619ca85dc56506ee2f1cb958bae978f0e242b28bc6a13f3d7466290999eba120c8704fbf9f7e0cc47b34ce181ba19dc136838f15b22c2c330911697af33845eb50858f3e0bd283ec56520f731c483ac69718e5331623f847921aa435c31886450ce52eb653f8377175105ae1bb8079176a2ebc5d6878d02d63312556caad2b2a2a6a556c55f070230b2555c38d06ea2a9c5558557155921b64368f6697632ec41bb945897632ec434b8bb4a0e32abc34b8ab2a0df3d741658f8e825b04b41e7506d98522a541c08b9aa0b75d94876832d22312bc657890d2a08b437c1659192a0170f9c8694caba1ba464419b91a6867b0cf427f431182520c423f4c42907f6034219ec10d09fe32ac214873b1e7218543f4833d0c6249fc1028e1707d22cbc59480c51039385e80582cd21a50cf63f48e4519561cec27f8f39085218542518e17067a2a5c622807d17390cf619e8e2709ea137cb428e4111c5385e79c8e6308520c5c70b8dfd2aae0c3c103975e9c2f0cf4713811125c24b8c6f847e999561cec27f8f390852185473183950fd218c493f82051c2e3bdea2785650c21385e6f88ec71a9f5544a3a47e989fe32ac21483951e72185473187e92aae0ef46fe919b20665b0c4718d4f130e31a26a7cdf1066248048dc47e98fd240cca9892e128d6081cb7b4cab9a9e0e2c65582ec9a9f13fc33b82eb1cc6404cb2689f9208a5c5c7618e0f04da0fd490a8e172e8e353c68e4dfd9dee37f2822d0132c9a27e4b8b8bb381ba0e3c5d94f3b9376081c092852e9c8b3d747c782c91e7532ae7318f392c9a27e416c826d1c8a20724c5cfd303ba413a1e5c98b07952d1e27982f493170f34155898a968b0f5c5a28b470cbe32aa821c4b7208314c42c18532a07f163c297503b8e9e0f2a655d30919560f946755039822a045c8bd4ef788de3bda81bd23f1e7140c60138fed1e712caea988b2aa05745fc84a8323222934262d08afe9a07340c68485a11a01398e8158e62968f0f5c5a2865f168d40b67ac8955142655e433c477f808e07dc0f8877e8cf3333c561856119ad103620688fb0cf220d2815c2cf22212d3639b863512d12cae30192f10ec525566938d1f0ac22b721f4c3e918762cac1f88c5a8a735db44aa43e987d233641fb8b4c87d30fa429c50239e8243c2810d0cf292a444a80fc6ad2c5d2e0e1128b828b0f14cc2c38530a03b101c09494149fe317e499d4bc198b23fc462c8b97070a29e2094c1291781403e1c08ca08f73099c1af87b88eeb1e043ba873ca00b1e74b034ff58dfa1cda1b9ca7b06e629f27f6cff512a10cf68cc833d1fda13048074ff187323fc2670cb9b072229fa5d3c38d174d289e67084cb09a2423a502ca27140a156c5124c6998e2) (ReplayFast.packedGroup 6 0x289416c80771ef905ae63b869b18ad0206039861100ea3dc404082f480eb061c2ad807529de01cc01a866b02d606640c880271dee0c5a0ccc66d0c02555cb8b925d1b76494478b95970d4e1d3c119418780e641ea03ac0730c2201d401a873b00e641ec2ad816b20de19ac148818703220b2c8964191a42a56840434187891e4c920b5cc690d2e31aa03ac0350e7601cc87180750e721bec634816b0c1a1cec33680270e72251c33d86fb0b7236fc2bc8f5d13a61ed403b8a0505d64b9413a90a282d701cc01a873b21c63d7417a816b153e2a4c10488fa82d71cec7ae8191030e00d4336802700e636fc4e990e300ea1ce44a3867b0df631a437785b90af2195483a855b0f2e30b461e8415054620f419e88ab0b3a4b0a03ac79f0c223d7403a82f5289e156c0cc407384da00d403981d929de3d74013816b05de0bd43cf827d2eba4b6c7b890e12e561edc39e85d505b2400c90a90b300424c9c86b82630a3a0c3c31984230c6e436c85f89472e0e14dc35f867b10a22bdc32d87f084fb19ac136802704f905ae0b5826d03b2009ca778035062f19ac13ec951013639520ecc26d006a16e46df873b13a63d74871827d05ea1e7c2bc81d920aa0c9c85f89bb092a3ffa0ecd0e30e160c5c292851b21aa436c31481d926650c5e2dc8dbf0f3e15e44e9831684fb09b439d90e31eba00d4039870b08de082486f8f5d06ee09f482a43778672434a13ec52504fa00dc86a420981ea11bc24a848f021a435486b8fd90c52015c2678c8080e709b401a80730b7236fc39d89d30caa19b47ae87b521c6061c03b802704120bd43cf857903b61bbc37d89470cf60ddc2ad890d145a243c1518277067a149428d90d50716436a19ec33d21c50a8e151880906ad0dde33d807721c624545278913145e0c5c292851b21aa436c31493330d6a14dc42190d70fde485413b90a2862f3cec18b420984da01cc39d80270f6a00d433689d31b7e16e4104879f05d615e40ed92e50df6251c851867b04eb0e1c2ad837704ee09d4606438785d60e1c1bbc26121c63d741bb85250a36435486d8421071718a4b2d9332870f09dc13a8c0e86ef438c7ae833d9e7642fc35b8261092a123c86a90d7084218a47249332841300d413680731eba01d4104944e84fb149428d90d521b618a421681d98d6a212445b81d90db108262ad873b0332438a0ecc3f521a506662378495091e043486a90d7085a384c42186150f4e49e4851407384da00d4a7787b500e65d7496d8f7102d60bd43cf90030a524c9a0b5cf711a22020630a810d1c2501ce1368f5d00e601dc03a87b529de00d4a27826d0ab6020429390de810309b42ec848f010214840b5970314a105ae29097030d2e2952040c48f21ae125486a86551c7238dc237810d1fb2133c21a88430f4e113c22992790c7a18ec85182a3100a201c95187f3118e3ae43a0897104660b8460e4035806a167404081992c9a05ac62c8ba114f21e4c12185dd115e20fcb468b9914f22e841218b9b18b2593433b8ba319923ef4b2080790d4228641758b9482d7076404081992c9a05ac82d41d981020664b26816b195506660b58081033227e492f8c5904fa198c4fc86771f7a0a6cbac419981020664670925e833309b40b58081006a404c0cc909f01ba0e3c1ba8ab124a2145c28d838f0cee2c2cb148661065a0cac84e4199810209b40b5819915b209f433b974683330204809826d006a19dc3da8f710a36047a0b5c08102d659340cc81d924bd0666b26827d24bd05ae040803502d606644fc90bc833303741c7837515623384945901282d7020401a925f2026146408f86771ee1020619e90cd067a05ac0cc8081006a167482d8dbf0b720ddc542855715061bec39c879f1516082453e43778aca0ddc5e38d99175d0cf60b5873b0332020401a859d067a0e1c308807d1ece3aa47dc82cd05823d1c44a8f82870f36fc2dc8387153e2a6c37d87390f3e2a8c54983ef26890e1e2b28393070230fc6cc8c2e867b05ac4e98dbf0b720664040803504da0e1c4f78fbf20c20a5428d852521560cf44714387870e1e7c19f438783b615e487b433f871a0e1c56386971e1505ae0cc8081067e0e2c866808103320cfc1c5839502d651621dec0d11cc505ae863842902d50e5685d838ba17a2b14556433f867e433419f83bd01010cfe8648080867b047c9c9419981020e543cf833d0dfa066439c433da0da2eb41ba838d154d06665d88199217a02020ccc081072a1e7c0cc85b91b7e1ce42bc86fb20da2aac7164199810200d40cc833d1c5a29fc1bb928b17510cf68808080833341b49458c468103497c01a859d0102066419e85b91b7e274c8858a850aae2a0c37d833f03b50cf60cc976b010200d42ce8cc5067a2a142ab8a830df61cf419fc8fb0f3e29f219ec5650a462ffc1fa96288333020401a859d033216e46df89d3067a427c1368a9f15361bec0ed879f11f62a4a19ec07d1eba09b483e4199810200d466290991ee209b419e8a9f03322a6a19ec5650abe0664633408197620204141cc4b0d2e3132040d235010209b47ae80770e7609b46df85b9050628ec19e879f05d615e49728c17258a321219ed00b198d0a0e39d826d1b7e16e42ad82830f3e1ce42bc86fb190628dc17592e5258a3052141d68521a5020601a89d11ee2149c040826d188e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec176836b056a32bc15941bf85b23ce204dc09b1c25042614782c11edd033e71689c50aca157c5f640c987de0f5455f409f819e00d41a586eb0dd2091404f81bf004e0c1ca2794ef1ee20cfc761834906060c141328109264a047cb8b8f1700da5ba41448519040a032417a8b852ede1db457a868e821300d437286eb0dd2404c084849b264e4f743289321203e5ba4448861709de1a3c17a876d1709042618286e90a4610fc10281092ede070c39f4265a61a1c6c2ac8265023e4fec28c8b031f820a6c88d426594da0fe457d40cf813e06fc7b89215060e00d41a586e911d21b94122809f037e0cfc31d80cf0936404c08f81790a1a14647618349062609945819236819f148c04d810d01a2033c0e1976e848b0d2c01a809f037e3dc4183816106aa5ba412243558dd214a4290849b0b010d2e01a834f013e06fc7b881bf060e027c2ba86e1006a0d2c18182f71d861ceca278161261a156c0c98355264a5ba4735435596fa35bc1aa8cb68aeb1c5c38d85748dc3027c0df8f71006a0d3c01a863b02c2193ea8e8f388c770b64b97436783b605443844363803e074c0344245aa3a026a04fc035037e513c183824506c618bc988971f0c023b1c3ae82cb1a0e0d9c31d8697013e1e1c3274363860e06fc01a83630dc20d3c04f875d9ca20a5473546e186c60c1c30081be8c9f41c41c18b0e8c7718ec2b38381193d18ee585846587062aba1b1c035060e091431d86472e365c7ca7788950dc20d3c1a5804b024a23fc084810d05de0d8c5c2824f03de47fc232828a86c700d412283070c7653bcb8d834b069e012c092875d021323a417a82ed05020d8c0848a488c775c7c79c92b305b25102122c0350dd200d431d8dbf0eca193c3ba8245070d1dd640c834e8ecb00d431d8dbf0b721d941c3863a8ecb1e7c12285792d3e4b9417594c28ebb034406982eb272d193e20a879f08521074bb982ee8c7706fc183827d9e7209f4300cec70c020b3c79a82951fa509f630a82d904f91806147829b059a3cda183c1bf0c760c1c1ca86011d861d74165849b0c9d1d767b88ec32dd21a7616282cb2165180676182c5059642cc20dc10d160d0c1e3ae862f0c0218eca2781bf29de00d41a4906f072a1d94b8f93110ce2190c322810d05ea0bbc34480ab05724cb418183c307820c1c34e841b03361dd428c854d292200540c04775a08a080453547658eba1ba401a475d8c020d3c01a4741a01a0b3c8c4471d95ae197c56c4719821a13fa131c26315c91bbe31786708dc30b844e742338d0e1a2c11946dba64a0642353c1612a39027e025810d02c2027a344ce510522395232dc7e9070d193e84f92348c7b561c66a463b8c021ed41658b788c1b04a41894601806a0584a8e83948bb3040408481e08b430f040e9441585ea10541764581823e404a19fc193031e0cfc3c34575a23e0a6c7e1442380ee08fc4cb441582060ba2209c8490e2627621cace171c825c921c5cd7f0ac235a21c3c10d05e90deead8869928710dde292834e867f0a747a9433d8dc217b436d41bfa21206fc19f833c837f00d41bb91092aa22a1c374855b0b7236fc4e98bef0df6076c601879f2b3e2f24a3195db27f649742098bbd19722fdc17b8835037e4a6a1bbc03514e60ddc88494590aca2ec21bbc655006a0dec884945901ea156caa8837686f744241bd84ef28ea00d434c8ff917b61bec35186e913462f0a1bdca1f0d3228721bbcbef0df61ba48428738829f058c0a742a384da15d213ac495021a3ac4268881c81bb0a6c7de403584ea1844151803501ba497c01a827518b2159c83d4275854600d413a837701ba0e3c585437784ea00d4151826d21ba56c41bb8b0516162c3436b90e3267a3dc408f85190a1a342486f4377854609b486e837b054609b401a82751b02437434d90a884eb00d4151827501ba0e3c34b8b0e84eb0a8c13690dd04ea0ddc1bdc567289d0dde01a86970d32351a151c0350546160465442a38546497a1b9c37315120de453d437387222a92151c03505450cfe34c9754867b5d2c60042a3a2120a8c18bcc010d2e3012151c56728b100d601a8d4e83b32e9c1b941998156061e16e961a81031a240408a9306f62a42040c3930702309a01ac03524be01cc0c3842905de0b640404187806a497c0398615010339ac14d8075a1720b1487640739d5221b201ac0750f3e100c039803501024b6cb95873d0df23dc468892151b0a0a1c24d801f05b2033c04dce35194d02060c38073010218441c08c310d2e30ca040c1870c2201cc0c98187006a020403a8403033231a4447866d0546100c0cc888f0e5219ac336879f04661d3c3a489cb0136329c05d81d9140a41d42ad921f18ca168463541d984b20bac080893103b240720c3c07306ea0e348388073071a020403a888f006a19b40c382a38ef2242c363893504fb10a41774187880600d4336888f0da619ac11987410e9e1d240c38275161a2aec57f83f50f1a06fc2d0875d11e623ac455882927722a3c1758719141509d634c82638d2e2ba2104c22d0ec507669cb80211261061e58286971611020603a879f00e616e46df87390af21bec0408611070230bc2ad8c2c81030dd43cf8579071a41c203ac07300ea18441c98c410d2e310a03ac33f00e701cc30881870ab602043cf807300ea34447b887b705de) (ReplayFast.packedGroup 6 0x2adc82b432b865a0cac8324a8595e231fc871833920a92a0e0488a7d811a00b23c0c76f0f0129ee24784ea86530cbc194833121190f7e3b783de937f04a41854675937e19d4af690608b4f58742d343218642595253cc45d0a9922fe45f90e694ef35b41f88b7a942b291c50a85a9147d29b68e591f5066e445252eca5d2b4926fe84389bf21d929a647d8b7494bb167c2d68b30949f018429f4a3b947613fa524cb1f1646156458d464ba42a48e432549d593aa16c44bd4a3b89122bba380c701076128de097802c945f10141854a2d80c612446864a259fae52547f1494f804e54344a741c9880a072250fc52b024e145234ec1f50d3928661d686768b4f35042d38d748d9f0c2c36783ce940b1d3c1e64127824e14ca0a5c14b13bd280eaad8d3c8f0b1e1401649f9849e2532390c7930e4127be12b8d8a93db1e746d745d9ac0217641e849e19dbe3392380c70112f1277e113821f03f92766273849a878b0d6c1ae83c51222066a4cdcfc3052245423b5c29f05263dea190c99b0ed60c8447f90a10532433a4add0f121da1c4c879464ba7ba0a14325806509d51e368d082070a591e263c4878d0f2e3602075c0eb12b527462ac8bdc939f04a43604943928606ba4bcc97907611bd664a8c9f0dea35aa4d1c4611bb9266eb2a876b120d24564cd89150642268a4e2d0cf21420a647ad41f783ee07c40cd49a39f125cdc89443e599622dbc1f28d46817302e4492499ba1ca45a419291b8932f1b3ca1443c583360f14188476b863a0cdc7c6829f230d13a6185876b061a04a427495fe92f7512c60149718e02373a179c81905e525be92a91b492d75d1492883b092271dbc4894947a3e64c448a5494592fe31ca498c1c70b29242ea72890a922b43fc7d982912291244e3bb877d1acd243e9938284921b483c187816f035d1f8643687e092170a1c6c88e8d05ad241e7b6911f053242c247fcf6d06423d6a479c0c101f123ae8318339223d23a6474830d2bfe1daa474c3cf17fa089caff834a917f4704149913c912b154c4b787771cc122461d49076911f14c4103853890db3c3c88e831d23091e063bb877d0f02359a413ce81061d20761cd907690330a2490a9238901343bc82b81df1fb52016ae689bb0a711ffe05989b287871a2c1e18de90d811fce5a08ca48fe30b4c3ff47dface22d0a3e8c24712f51ed669f855d1a591e1e34d86de8f0b249c0374775815e1f423b9c665274119fe092867e8e7f1dcc39f8a688ee70fb45e2476597d61d947a4847d1e7d1d9623f848320691d7632383f517cd1cfe1f78a7484eb0f0c13a40ef82fa03ba370c0a71b9503be077909a8c8f191c5d246898d122f341f38ba48d3b05340f7800900591a261fa83ef173107660ec8bb31781191e1fc8b108c0316bc4f645818d3a39ba2bacafb1612156458740c981922b2c1f18ab48abf2b749d28a8c89fb0fd41f38cd887a35434b00438797c22f0c58c8bdf0b4623ea1b9c66501990d8e4b591b283b30dcc5e0408181020764a44435580420d8a13ed301088e4b82039c5231af1001e003807305ea04341ca827d1a9d001e964800686934b245a342758d161d4a039c00725920d540398257259e25740d9827506910dfe964838686ab001c964834919ce1a644ef4349872a04341a4434b82520c3a1a4d681000d0cfe2418fa8860b48b417a42958c8a13aa003c0071a9d0396134877281371ab427d4073843e4d4a01acb9f18b215645d04007806a4ed414a82ed000e00d40d980730e763dc416c92db259e0bd4af791a107a22cf47614007806a0a54a7792cf067e00d4a778007036601cc14a834905da0bd4483825301ca026c18243498c020e5214ac29500e50c6e3228d94813736fc317960880e700d40d9807301360bb418d815505b20d5404d82ed06360b64039834a8137009c039800729de00d49678255250e0c6c31d92151b220bac04d8dd9015a48e427e431b9ee201ce33b8007869201cc00382ed05b20c6c1aac10d01350d2e068809a869301cc7b8433f8c8e3b6c17a407380e600d432392cf29de3b6c18dc00705e901ce24a8072860b14ec20a427582b60dfa039c007006a0bd40c18073021a1802039c10d01ea11bc7588275103a189416690a32aea3d72003c03504aa4a1c0da8171000e0374b4f8072800f001c14ad22d0069042615782e8800f001c01a81b304aa4a1c0da8171004e53bc9678f710c7649cc90a8d91009e0bac4a2809b015a2c82003c03504aa06d40b8816f045a4a1c0d98305092a5a7ca77825504f611bc19f815b061e180429d933d036e0a5472f8e4d02123db47ad87170636001a14ac29b052a42c485087170636316219fc10d07290c1601a830504aa4a1c0da81712d3e06cc0aa951d0c010c1601a8255036a05c4943969f04aa06d40b881b302b20c143448f7c860b29741ca42658d5a48e40789476813f1224992407380e6594201ac09f1cc6196c01a809f01ba353a01ac677092a027c731810d006a027c92f833f060a19dc2378315245e01cca738264867f027c92f833f00e90a263568288867f43ec7b382ef05a619dc237971f245e02ac03990ab091e44148c0880110ae212c22888e109aa12ec8864307898647ba06ecead1c360a7406e407580ea0c1616582c122b90c0e7b3847b22090a2607882e884cb0b2c8d9424585b2)) (q (ReplayFast.packedGroup 6 0x120c23b8f62847b30e43e5869b12f508be48695ff045d082e38986d882a7066c0948a94825b0d2caf0812c8127446c147914e810b14a4042810f036502162918529010a024c39180850c6652b2049c10f0126148cb5583a50dc61ba439587310e660eb404283710a3a14a431986d304a6060c11092d1035e24340b892470886005c00d84f51282082c03f8bcb073a192c1f583e91ed2054a105c595120a082a0a9c23d0e4103d6759848308f24702049c0850a4614a431982530306024c18a8343074e5a540a985e709e2491ca5684430eda51cc968801508ce0f3407a8271073a2d1459f8fc108f247b21cece9721de45bc844924d23a109c659e9645187209c4b2a82858c2a3ce2138c9d517b216c458b40f581ea2cf44594153821e024c1d387a3010a5a541ce83430a461474294863304a60884a3992d1035e51ec0b8815317e209c42ae8f692e7615c414292cb05b20f22138c7a3004e16542cb96c30eee1de4105c653037e0a120a9c08501265a541a185230a3a14a40c181530bba44548f9829f1f75054e2948253010a024ca3d81af25a251ccb4a83a7062a0dc4291851d01ea01fca3585952d8622cc58983d709a6295a049c6330dda1c9c04285230a3a14a4129809300e61c7a049c6331fe219bc376861329d2499c1b886d30862094c0a983b10e02101c0b98edb035e089c038893f0125054e3198ff10cde1bb4361861324ce0dc43698431108201c4044808f13ea024e04982710aba38c40a9820a8abb17d44fb94490aba35a46e98d5c812719842fa89f70126267c84b8b612885024e0498b26908318cc37686c329d2499c968947b05d60f3415a8f388e4751ec78d471f876205cca5681ae8bbb42548f8911523e640ac08b94a284172fc42ee865f0415198633b902b199247ca2eecd131aca15746bd420b8cc234520a9cd1917e2197c330826d15ae2d8a049c65d10ba1c8a042c4f3289e14a404992d10a46082c294809325a210fc291851d04a602142ca80270e3e25b2042c0850bae14a4049843f06e2148c369807f02a6264c1d687330e621774390823d173a2f7c5e1957317cd1c865fb8ba3179255cc601423dacde4b0c457883f047a2c44592947f162908f611e8b9911ce2e9211ed329047917769cd825325a225740d7816f125205c411080271ed225b4b9d8571050a4b2c15583c8847b1a545e641538bae01fc04992d104420dc43698153074e5c8466b8d391a8e3dd4207415381263fc499e8edb1ed20c5a042c5d70a52094c04981af02e24b44a39843f08de0dc4291851d0c661b4c38580850ab217741d38153004e25b411e8ce317de280c6b68a770b563a5c9889140847b009c11e8e9b0e3f02b437ac0b71e7108f62ac85d700fe08f42ac87930e16175c37a92c312ce092454f46f58cbe1c7a2eec6330a521474291846f012610fc04285590e16175c968825328e608843768ff10c264a4c4b68ad900fe4cf476d8f6917de08f65f9869517b9021638585d72736094c968895d035e05bc4948221030603d411e83a70dda3fc499e861325263b6c4b6857715b201fc8158084847b1e4c38585d72736094c968895d28e60dc436989470dea1c8447288ab15ca054c420823d0b5616b45c8423da63e177411e8b52928f175c9cd825325a225740d7816f125205c40c18ae5062a054c013896d128e01fc74d80ad1cc5251e38580f51f76445404282910cbe251a572c70b2736094c968895d0761021684a8fbb222a40e4580808495b3031c9c74ad787e643ba4b3c9672e8258f238fc8a71152237c464968f0e3d2b562d485af17e92b4e5cc934517412b363648f388eff1dfc9a64ac7ae9e3a540f88008958b4a041ae96f6957f0b048ad43e187c20fe46594abb8a6252bc1a6491b92360b14b2a4ab78986399255ac4cd1f15225e44b8faa956313342619092955f3eac2658f3e8a2300942888eee955b187c2194aab9ffe26ea4ebc9d7097928be6f889968267009c0168133019526ee51789ba954f0ea417a4aa5874e0bd254fcb5516a215645a740f3814e03ca54dc3f307ea2c924f0c2730fd525167b488212caa0c844be81e3166d16962d28944934b171c2e585cd1a9525fe5c589e11a8d169e046896c817302e404345a5934a25fc2cf8c6e80ff169c03f8b6b171a16945c04a57a0923d1c14f8fe4937b57445ba495792ae295c54d8a4092af255c4de4a9b8b4a297a4f0cb8b172616b46bf49918b5a27842ac899116fd2a662d585b11665194e0ed86530e91296661d95d118a9255e2d5859f14b1087e7a7908b053e415a076c21f045a03b40d847bb8172153a114c7bb0016020a099c949026504661148118929f530c4a7414b804e052a2d3c9570b4d2a560598fc68d571aac7c04a9389223f82548c1c71dd529e63818a7893471aa44d147898bae1e223dbc79d0f6d0426074810885cf1a1c173426b84d62a62014c385005105de36381768b331d242cc493b8e9224ea08cc21b023126661ff8f2c857f0afc4cc40b9844a08b405c4a8f9292080a4cbd00116510f9e00b8f1287b70f9c1ed83f5195904b6187812d06190c2e0929505132e0c2a546c22108d9152e2a5819a950b48e417743c38786076a236d2d1093651cc23649a7934e3a4461a42e785ce5782196c6030e110afe74982be8657480c8cd8df904050ca654283290656) (ReplayFast.packedGroup 6 0x73c117875c839f0bac01a962702e2243cb2a8bdd17c22f942ac8e6282e308bc5e740db81b613c405b815b034213cc0b886772d56146c4b581cf05f105c606d84f3016e00d40ad828502e1036e01a80b702b6036c0d0837104a60a04176896b29de146c286807f289e23ec18190330c790c0e36e868509790a0601a80b702b605640a480db03420bb44b584090a42146c28680271e72185414080b30b422514016868908be0afa110cf61090643f206dc22101b602dc0d0848f05f33ce4140c2ed004e0a0420442219e72036c2778035016e126c99081a102b60bb42048d4f044259520e9c3d905f20cdca4940db81b602dc0d0802705da10240e982818c2a02cc76b41d3806a02dc0ad81a101b6094c01382ed081253bc0a484f52cc648e414486dd12720a041d88303097a5a0c0e943038b16163c2c88cbd0a55074e25e88f703a5036e05b81a102060bb4a77840901b60b7405983031f7226cc2fa4303816e056c9c9803502e108861e983c12dee01fc34485c31ed105c651782be81b74e4c1748289287d02de12981af02e605c40b79473006a01441b8802712da036c1d583a705da08842778b4724e6136c4998303045e195413d8313069a1e0c20a80b7167a44fca2783d92ab62ee432986a31a4d088601a825301b60e9c1768051004e25b4b4a8f39048a0aac59e82be81b7094c0d7816f25a251cc01a84a5075a0bac20c832d0ae2036c27782212e3e0ad41e6933d0b0908860d7817302e205bc1109473197e126c1b3846c81b7094c01a8571035e05cc252822125a20bac6c883ad28e60dc433b82bf01b613c48d7857f0f9516c654d86468aff238c16487648ae306bc0b988f112190cb612981af094a10641d6803500a2009c0b9817102de4b441109473070e250c196857109de15fcb8f84b7267a41022bfccbf24f6126c1b3cdc706ce3fc42c2457186e219dc06d432d84a606bc0b9822128e600d4b1a84f123c23fbc25b8dc706591296129803500a2009c4b681af02e605bc110947307620bb479c82a70c2a0aac16e80b707a60facb2a82bf168e0f644da43eb8e662eaa15fd6552c4e2ec206dc0db045e2fc206dceff01b5082e7f8828681b7332462c822f17422c4406d8b9e82a70b2425240938126279201ac10f0069023eaaa94710e064b5201ac035000d02261f783ed172500d60a9810502a6023c044803502aa094c4a641bfa9de066a0a9c10d27b200d207ac61d0415021659b85ad18e500d607a81590292009c070815b04a600d448182230a4a06fc279851f03520684042810d092a13bc24481530ae20fac36089a707820afa2b8c1a1004e038448182530446054c0d48571004e0bb403f946b03964f54a084571821a06a40c18a6d0bba37c42b8415384a60e84175841902a515c681291bf23a63e8c74b803129a500d607a8525037e056c28f808509e606a40d08253092a12242bf9487006a0fae1f588f9021a15c201ac9ad021a0dc42d8866107420eb411780348cc3261c33046c19d2e2b4a2bfc1a1290e1f8408682530afd198662088fb18e1194e2ac87591a3d119e69f8f291a450fae52e899e837f03d40ad851f0a4a05240ac825308ce35e4b5585e70ede1dc4086810305da0fac0df897887d70fac38784148b63472c165911487d7240c1f585a10445119e07a852502b20434081815b0a3e06a40a4825329de088c73184670b620fac2d08f388bbb446c8fb833723a1168605985a088cf3ce423380b30ab9119ea778f390166061c0e983c70bea17744be8467045e2e922eec5dd23a20b2c88d45f5846a19da1ebc3d72095177632a8cc9075a0e944cb822f15a516c604280f50a4a147c086825329de06843f0857f80fe23e42b8cf390abb51ac97082b90e9a164a233c3a524a215721f5d46b1e0617f422143d7859a446a1cec65d0e49054e0a98e8d11d10c26184861686070f5c1818a49073a25fc1f58be10b622ffa1cec9bd221103d608680f4870f1b3c486423d859e3fa207ac253021e4e6c968895d01ea0e1c11e80f504a6043c9cd92d112ba08840428183045e18c450c8fb92c12128c4fd834b082a14e48fd8443002e0ae41dd89970f4a3afc9609007059a430211ec0f504a6043c9cd92d112ba08f41c3c495045d08f6087939b04a64b444ae80f52d2a08be79c863b1c1d03d6129810f27364b444ae947304420dc404280f50caa125450c84a32d2a0d2c29c8b9917462e7c5888b9b0476398c2ab84a917421a7c278869718c503d6087939b04a606bc01392d112ba08840428183047a03d421e843f09de1224279896d070e0bac20c822e870f0ec479c82ed1996009c31d923f055615fc49d83d3137e01fc2e1839c81eb08f4087939b04a64b444ae947306e2021407a83ad070e2fc433a8c59172e2c446648b9b29962e821c3c253035e1064175939b25a22574278822f845e14e486640f584a64e6c968895d07623e140d7817102de51cc11083711cc60e1c40285390f3a243459787df0c0a11ac07a438797322e7c5888b9b07da155c07a8ba10f3a265211ec253021e06bc9cd802702e205bc968895d28e608841b8808507560e9c1a6823d087e2d1c4b682ed1cc63ce452482dd05561b04a57876d0a5e51342ce8387018a29a45dd423d874e0eac11e8b2f2c890fae4c889d0860744247508e2b29c21a545e442718606))) (q (q (ReplayFast.packedGroup 6 0x4a0c3d082f491eb317c3ba47058df21c141da42878eee1dbc16b828680df277c4fc8b8300dd0d763b7835d137523c63cf83a311e923a6489854c917b009400b82ab1179050e14d832f0285190624a864091cf11fca7348e586e2001a467c063091a025a249c10f092659fa459c28f241122568b982cb21a121763ef9262908f0114a48484180c2140a413c1d52a3904ce0308267008a39fc08295a3034606ac3ef8133146e066a0a2c035028a5432401c18d08fe27aa3efcacf177d1c3e087870e873f3a5402e8015023207d41cf479780d25a7a288d5e90a22396a304c227038218223c1c07914391d765589091098e423a3acc5cb0b9234aa3a8c8bd05dd1c062e6869f0e010db6423926c8657009c195412182420db23a6c0271296466a3a5d2a91d9e07fa398cf870eae3e32192d145214a0c9489341e5847202fc0f2409393ca42b40494711ae8e1c6c38b911e829f100c01a814f0e211cae087800686cb0d944e747279af213fa392ca5b14c10f161e288268d0317f42fc86808deb081ca3594188d97089412784030d9607f4082877a8d97017c1168225049e100c3658463093d15e62bc8dec811f023c4d64689806a0bd22ecc79726ea3ca20fbc071000d058e6bc814f04b2100c01a81030e2203860a78027029a03842318d4f04b2100c01a8163003e070c54786cb0a4a0e8c731943912461bd4a49416385d6096420181630a4a17620b1c2eb04b2100c0b185270bb1058e013814f029a0384344841905d60964201852b03ee058c79c468985d60964201851b0bb31a2479c4463821e053c013814d01c210641758d4f04b2100c231801f018e070c101819b02fe36442ec83a90df6146c2a685250a4e4a0c39b8721064e123c2728aab1cc61b24391826d122a082c23f87ca8e4700d44848c448d93524c16583d88bb305fc01a81610769118e0a78027029a03841758259124a14f42318161006a3c8c1da446384b2100c0a78027029a0384492892f08324a0c043845f08c613d2223c03503f61762059c6c9078e02cc343942087630434731414f829e353a0b1c2250566586cba8844706820d6c413414f808e012c1758017002a053c9ee8163091e383a0b1c2eb02c61a8c79c41638832100c1d8846909ca17d40ed8707045d053e0b1804b008e13bc278801b002e005401a8723029e5894731472385d60e8c146822e82c7012c175801702c61c8c146cfb905191c8e023804b1c1e012c1758017002a54d479c4163808e013c24d804b05d6005c0b183a32e3e0a320a7c14f0769058e201804b05d6005c01a8163076a3ce415b868b06951c8624795428e3f4a6460c438993722f0c5408389173909267d78ac884830924669824115c509261248ee68c03180458f8bff17da143456a46018c0216bc2d18bf30a1a2fe2300cb1b164a143430043278c8a123cb7540998b7614344a985e70eee5752010c32728c1006600c802101311c3e1d3809c86c311fc1b0470181b2233a1b0c4711f6d0a1e1b082868c7b0a64af5458b8c7a1a6c2c546ffa42a36441128086894b09c42528f6a8dbb15fc79c46d9887e0142367c2bb053e524a361c50d00fd1b0643985068d471a2c15b4689a3364b8c36446619f922af47ed4653adee170a323c6310885185626391de8bbb031409c8fc8865b26fc41381c50e960cb41e745a1ae32110a2c8d0e913864722044c08919d60fe45aa458f9ed60634831458b8d3233a22c2c359104d15fe5c186c9170614f2129c35b04a6066a2b8d7211a8e1a5c6a144db806a337401a8262894b11e4883446d8a6614c473685bf16d2249428a42758a8209d40ed4409881213da235d0412a61102615d818d144d07de5db81f687af0e9c176414782de051a1e0cf4d1d760a7c14c950b120d0ec60a8846a875711fc23e8f6a86cf02cc0cd434b8cd64e2411a42bb9dc62aba142c4e1016b02d41428910816702cc488868b05750cb6ade86bd0c16209a184d527249d01b6133806d00590c0e8ab82c121bd0b0e1678f5e857f02d425d42858b2212f2094c0b302520f0466d428185c2360a129c0b30782550418840ef825203ba01ac10f021a4f6401a422387424e643b7841c841705c47af41cf90060c220b8c8ff063a0cdc7c6408582e22a64042417198b6355c62a4035821a00d2077c34b2bfe26ea01ac10f006a001a071cd21199a256469440db9e825d3481140b784e60b0a01ac10f01b60eb41d08403016e05240ac815b006a094c0718d7909e613c433b802701c2088c17c80ef045e16c2077d62707b205c2071c0db05d60e8420180b7029205640d0815b04a6009c070822301de2864972848f01c6082a077c0db080602dc0ac815b04a6052401380e104460bac1d683a10342073c37f920f01de146c4d6828108be072c2e14281816e00d40ad81590292036c0e781a108060e841d682eb004e094c07082230dfe483c077851b023e149c15f828106422a6a140c22f0c8d03be013814902b200d407790330d1a02d4016889508be3632077c027006a03bc24d845f041724e40598f3881df0564013815b006a13d461c81712c4e0a0410580ef039601fc1eb42818a56143403f87e123ee1d5c62d41cf81b6100c05b815b04a60bac1d081a1039e0a041428acc85f3162c76742858ea2170a140c03520661a3479c41cf81b602dc0ad83ad0742) (ReplayFast.packedGroup 6 0x40629c8101029d02de60380b718510a0e07381531f7209e4175840304b21e7c0678103074603bc0868035056e23d4231814f0a720a0a0a9cd4f02a6039a13ccd4f04f2039a146c10d021e08ba13cc73302a704340878424825b058c20540e78cee04b43e5828d1a9e054c34c810d021e00d4573807d01ce3d220a9c12d019e19dc3e5828d1a9e0a94350810d021e0bac01a8279118e2334462885b100e208c43792a302a603541968add0abe2aa42a28445264a2b7a196c69902590a96175832d054a1a6460c432d8d32307a152c10d021e3ca4463885b100e136c0a9c56900fa0e6424384851e920a94218844502a50a360968699187104b63e5812d2e42350a096c4db0cee353c2b4810f0cc60ff2073c2cf1f49033e278810f05d6096401a8403000e04b41d183b101ce033c087810d006a3ce411788f50519039e17580e7021e001c09683a30832009c086825908061bfc37d80071e721a3419686c8825b19dc08784f1020604341758259006a04b41d844a1875210a2212c3a3045d0ff603e8fbc825b5934809800708063ce4096822f04a6263a196c32d1f72583c323432d93461cda073c0e72aa22f8a073c2eb09e20434087872b025a039c1fe412d87520e6c33b822e81cf0bac081810d021e09642018f3901ce04b46a740e785d61a34081810d04b2039c212832d029d04b679c87792c161a94a108253025a128c1174425883213c4081810d05d6096401a840327ba13941e28539084a1ccc77f8dfd134640c2212c6771872036a1fec72317390cce17582590806277c36e432d82c603862e080e082030c5420c82eb04b2100c1d194670e66040408680e082030c5429c8101266a13a2080c101065909e63c8860e84bf012442341eb8c6e11dc33441c98c4e07aa091c903084a19f426184cb0246097c31381c9066640d434d8f390a4a145c29190491fa2411c826803f0f0e045c35a887b061e0cec25086df0c5640f446896e907fa1fbc13c8ff68667240c261833302460b2c8db4373820e0342114c03f0c56527411487fa861f14dc187433382460b04165810d160e4582187c33b0c4e045c35a850903d721cc34d81ea861b041c49089528393240c26384cb2096043426191e9009a524491b89648247240c263911b1206130c87e890309963fa409185170a4a148c8318f6b223e395c88b9113296a125c08b86b50bf2023ca5c91070a6e142443988d124c243c2047c107092e10ac28b89ad011e28b41b984e71475048e292890320c601c42658fe90a4625642fe911f1cae445c2c78123220e145c88981170392575c47e87cd066621cc29a90208393148c88f851722261ad408b91171cae00cc199853524a2142443e87d511fa04ec18a81d5061e0c34a4081c92a190cce244804d0b4201ac0338b6901a5048e29189590246145c8894123a22e11e488f81170d6a048c18a8ebb066643842228071222e129429b850910ea21444f18681215d25662658fe90a46491c28b846f0912445c889911f220e048c19c90f08247045c019818d0a6e36dc09f412182460484a8649039206443a4a9c497282e53140b0839e92070b2c8e347878676188c35a924f10e623443c3487b8ff222dc3fd803f06761ad443d8f308c0b240c5f44447a9de111a1cfd4ef073d088e12a82228a2718142894921a9de2482045d4ef011504661138118929711e44c4453ba9de14ea4a3c6a3273908c6a77823086bb1df41ae42e7821e0b9a467c491119d25160329532849310c412448158096032c402c1f529de20523dcc3151009101e20387b892870fdc4fe488f862a223a0bbc62f02ed1a76025869c880b10145fe493f804e2a3a49dc0271409144e2fe85128ee753bc3b943cb804e0f2a49ac027207524ce2dd9604924f095c2dd85e68f1f249c3cc878f1a89249e66a878b19b11be637c9064919f137ca384373820e009c02480630b42233c273817504ae489c4a4837285430a8438d8193247923fe0568027008a253c215892716d1211e030925a8ea308d4003473d808a5b7237cc2cb211914fe23097028857460ca62805d00be2da21fdd2c909fd0a56afd82950cdd0e0e1c18a8b176a0e1460243838706403c587438387320e0c5594095808e043c04e809529de022c023810f177e4bcc987852708220bd49e483fb0571104617a8b850ee21d421fdc3fb2c6e53a21f1c1b30a7e10421eacd071bca07f2137c24b004e302ca1d8a8325a1066e1ed819b04dd070612580270402081496880a90382011453e426f98860f5461b419b87c60fbc61a41098336092c9f68035004e06c40d9975d0e764b6c048892705ea0bbc3cf873d04de1be40848950833700d4013824b03361ccc0d881b30122249c33593ed2b4219b417786e311fd066e01a819b085606ca0cdc8470cd619b412593ed26be066c01a802713a6092c046809116924ec44d786f711fe0bba0cdc035004e024404689490496068ca7e819a908f4e6c4d48d0e8a7f00d442342e7892e14fa119c0af05ce1a8c11a40e58466039427282dd0d5d152e2a581da87670ecc00346cd8d9a398a497c0350771248e14989108e6f3fb439b491593164292231c40308c615fa489c6fb1cf65c0a2a0c3a3264a50e21e2c5410789244616682cb1fe50d960cd83cf06ca076a487c34f12130ca462c48ff8c2e24d408448f9806a)) (q (ReplayFast.packedGroup 6 0x53bc54e4311a9de0c421aad4ef06a91216a778bca88db53bc3424469a9de1f5a233d4ef1699118ea7784d888a753bc57c4425a9de37d2206d4ef1691102ea778468880753bc2e843fda9de3612034d4ef00d103f6a7780fc801353bc00443a5a9de1dea0a8d4ef02a10dbea77866486c753bc31a435da9de17521abd4ef0ba50d2ea779226863753bc2b942fda9de150a172d4ef09ad0ae6a77849e846b53bc11a41e1a9de07820edd4ef03b509d6087934c84834d6c2869664846708fc9db422ba45a1a22101c3a50dfa1e74b558257095a4fb20bdd4ef0ea10496a7787df2845013ea7780e104d241dc17682db05b21a241dc83af0e5a1cd411a95d906de1a2c112821d02f614ec17a812512760aac18d892d009e037e3e580df0596238a092c2a706e24b84074928304062a442ce852503360f64120840d0b150386115812504561a1c16e95bd01c1049639a94ef068204941ae86050cfe2b1413a422b868208cc11594ef04a65c7c9964233882e069c1dc40e1a9de1cd41a082ed04660384177422b84f6483a074d4ef05720ad46f28017004a03a4115427fa50613ea009c17300250986a778049092e52d44d885cf0bf618cc25e8d61207d087e024810082db25241ee40fb8496253206fc36301be11e42388f9881bf46b423f8f9a81af415c06f905701ae41fc1ab82c1160e41aa06bc0d71e9e0d5c82b82cd1f920114a48840280b70a4c31f805b008609843128421266e2b4417294f710861a4c16087a724461fbc45d8453230209fc9e5837905fa05b4b18924a81bf0b347e440d7a0ae00dc038862507fa422c10f8481059a0b04835840b1936210c42688450f4e488c3de87a9210e0d2c84096e920d22b4406f85db0e1a035c963823f275603ea205c2c120d60ff484584810c4a130c34c9083115a1a343f8906887fb07dc1fe8403858241aa1fed08700e20d5c17782f505b60b6416e841708323afc1fe831511cd0ff6a7783c506d614e4473436b8e664cf21b3c6310c8a122c3394357821a3f24166905681df53bc077434ba94253fc2b0952a860b043c5008305285d0cce176806f05dd0cb619682cf059a43ca196cfeb059640a218cc7112eb24372184d32527ba382217bc24b049e0eba175c6b5022e0b5629b82d485cb187c9fc42d5a9ae527a162c91d20cd0b0e3cc8ecc85530b2c1629050854b0154154871305490ade5338b1100ee2842154c4830c910a96975828c80f75a6c03d807d140d0a3614c831884f3160ca9841f983f202b42c194bb0162182c2364273956a3e2212cc1170611090e12781fc84771e242ef41538476545a0a7ca431e862872096d5312dee4b82080c063091a496a077c10510b9037e02a8299006e120455c8699295503561af8d90819f48c41658abe80df033c05b84f3021a043c01a806f092a122400380d51cc615041da822f02023fe206ac0d5021a043c05b806f000e125427980351cc61094117809f0d3256c206ac10d0206033c08780b700de001c20c80e101aa0bac12c8035080603bc1d8855b1e7215fc06f8101013e0ed2080c0b70912043c0038419092a244a06fcb1b01be2e7a077c699150d01be6a7872b01aa033c05b84ef09e600d40378101074603bc62b8c4f152e316471e82430bb103be05b84ef05d601bc3958101074603bc0868103019e1064070810f04b2100c1368f39029e0ccc12980db05323de448a828705ca0d7c1b341018e5601bc14680ef8832033c05b84ef02060bac12c80350806054c1da80ef0e660404073c98718ad01be0868103019e1cac20c80e1016e13bc279810f05d600d420180e7091e01440a992e500de04b20a9c0cf016e123c08681030832038427784f305d6096401a840307464c94b8f86cd0d5e0f1499e8538825b009c1da866d0cd604b41a58f38825b1d24465931a81cf043405b810f05d6126c9ee8e0e81bf0fcc2ee40d5816e13cca2740cf816e13bc27982eb006a033c09680d517f635546108b050e560e6c7528c9c81ab043c073812d016e13cc881812d019e1c2c05b84ef09e60bac06f86991836035423340df99163244607869f1e52037c46688c510de4a8c9e882d5192e0a9c154955318f504b606780b709de043c17584db048655142b388a9119204b413982a502a6307434d8c2482a7551445192a327960aa45de815304f10a96692869b1ab509e69e582a901ce31f2139c79304e6353a096d545115223242b382430f260dac6a7812d04e7197c2ec86990e3d04b60a98c11025a32320a9d545114e237c2b387930fd61bccb98943c825b551445188692546229c411812d13c2324c9e88c98825b554cb7b82a705ee4f2cadd8c92819f00d406784a115ce1a6458540cf821e033c18b810f01ce02dc279944f016e13cc086812d09421674b1b897e825b02dc277810f05d6033c121812d0d32308c64f8d5902d20e041398eb9101e204c41188ab06ae1d7c2ef412d9a86307c6938c8f2586037c9c0929681ab035446240e78736001a06ad2a3103e0352067c3a9000d02de05b84a101cd02de3958153016e353c13c82eb08060964073879f019e040c1d180ef021a043c01a8101025a0a0e0a782cb059a3cf20a7c2c31e6904b603e861081c309640a780e10259040612c8100816f353c13c82eb08060964073879f019e040c1d180ef021a054c9728283016e) (q (ReplayFast.packedGroup 6 0x24840fc843b08fa11c42598f1509263bd2259c107124209e40e480431bfd10ee7108f0d04f301040e441f9820e10ac4a7855f11f2138c27a405983f200040838027008a174c02c8e2100824d5c0e48f1904f23c320fcc001020e55ec21d81f91c32175442f91c483f300040838027008a253c0fc85308877174c0008107004e01142e585c7026a0104418935708262124443856d030610ac24c8f2103923c5413cc1f9129d000601d8de30002372402081c91bd614c413c8dd505823732198c5cb0b8e4ccc0c6847f2afd07262ea885f2b85000601d8dcd00760004b6c405788e25c446f34001808600ec2e9850108760004b6981c90f5a0cc44248ddb1be64ccc0f68d8e8077174c02b8623007600f4268843b24da1854424889d0d1212cc7848f1d0b8e3c642aa85bb19e613fc23f810f1b7115562e685c919e2348423884df1df112ce2e9803b007a188c268926d1092227434482cd1ca6174c01d84b309a215542dd86fe8aab1724b9344b3807a188c268926d059a212444e86890b9212cc72985831a7512ce3118615070900ee357863500760e1428085550ba6172c3aa84d3059a0b1c3888e2e88831c4c241856a80771abc01d8385859a391a01dc63500ae174c2e585c7120a1b3401d838509ea12cc2208d2d0b96171c38f444189ea24dcb8189ad0c22153c2a68723044a1ddc2cb85251c4224ac2a1844113cd184677c86271ce2099c3818f210c621842381c6851e310e1648283850de750cc3b78098870b174c2e685cb070a347c6a886951a990e162e584f1070a1bcc51e8a550d2a2942379c5cb0e0634cc3aa85bb0de51c0e0608b7f0d2a2dea1c2c5bd04a246d43b685e6807717242e5803b0eb21a646af403baa6224142e685c9070a00ec38189ad15d91c0e2e48905070a1c0c05d84f10de614942a789ad044a2b845048745018229ba381c59d09a651e4570403b80760b1c743403b8d6a5b4c2a7854d043a1dbc38185e70a4a1c8c6ff8e15007621e43138e0b2a12380a391c5cd0b920b3408b8e4f1c865a4c3428d9710ce3962366c8550f5a2274b6986890aab0b3436643858aaa17242e38d0b192e5c0c6b989ad15fa15a477e838510aa1eb416696d31c950e161c28569041a08543b085cb0c4e2374a2894a128351c7e6b486951ac91c46a98870d8a1a34ca357c5d3099617342558865113a16cc3578eed0f5a5b4c77284cb0b921bfc2dd97271a751bfe2e485cb0b8e5bb469646af8b9a12ac43287ad2da61bfc16686ae8dff132c2e684ab10ca22742d986f3859e3b42313c5cd0b965712050c0a10b9a172426496b70c4d1a162e585c708ee1a12350c47f26ad1a762868cfc8d13134c2d946818b9a172c34088550d3a1a24782469d8b96171c38994bd0ad65b2c77c46818b96171c3d688872da615ac3898f2080af1a7423785d30b9a172c34086a10dba125424b8f051b8a015c22788550f5a1254b698f210a2e17d42698f2e8dbf3cac2e585c72d8a38a236ed6e11c7d1a86244848f1de11a0634084890ba61a74350871308de17342e585c70ad6220c42784ab1dc252fc1638e828d03174c34e86a10e2611bc2e585c70d023b742b5888310e65b4c77c85170bea134c78046818d421c4c23785cb0b8e1a02366ce530d5f145c72546a1859a393a2eec60f0bb91a7634e84d10beb172c2e3868309da17d42868d2c8d0717342e485cb0d06347a34ec46f0ba600f49ab85dd10861e9c3498ef9091e3c842098f188d2711bca5e85d91e4212646dc400188de17342e58def26ae5b4c000803710ea363c4288491089e379a346c50d13491a2622780571b891a16389868193ba52f233fce830cd302947704665821e363a324c5cb0b8e1c4c23e856b2afa2ab215ec2bd1c7d18fe6ce844e8827172c2e384128c6b3b041648e3e8c4f17242e384c92d7518762e485c71b6a370426496e6845318747258f19053e0cec241818d045118562628fb52d8118463c094328c1f49c4a5e441388fa104c21645b7913e16da15ece83057a3b02306c473297917d62e485c71a6a1a646b845d38ba639722efc49924b5177631295248bb317342e5805708ea113a2eac4c3094d174e1658ed8860f133430a4233860e47920cbc7670ba6335203cc07904661f0c0cb45d38b9a33342e38cd30b96333c2768cc30b92334410b85d91466174c56188810baa335a2ecc5cd199a171c2788cd28bab1e7404c45d38b9233442e58ccf0b8e334c12b817511b1169e048808d127a283229ed44f251e162a0b5c98702d50c4629e8310890f3d141678f9e86c3005400f85a681f7092c01a96fd011a024424380fa84df302c0e1826e867f3eb419f847d06c10cfe19f847908ee3ec219fc33f23b51746276848f09222a322e7c0092a8516864888fd28b1f0fcc14bc13901ad0a3e48c8297051e0a747fb42979fd20a5c7e9408fa9de023a06ad4ef01a907e6a7781f88aff53bc5604121a9de04822b9d4ef0c190d96a77836481cb53bc072454ba9de152a2afd4ef11fd10aea77842a816753bc0594545a9de1dd22a1d4ef11d104cea7781328a8353bc3cb453ba9de1d32129d4ef04a50f16a7783c4825353bc09444e9a9de3fb2140d4ef05011366a77877e89af53bc56343eba9de0faa256d4ef0be90f0ea7783c2894353bc34e449fa9de1ee2246d4ef139d122ea778b68890f) (ReplayFast.packedGroup 6 0x148c10280010c6600eca5a81e309121254291851d0062364c6d88db92d92015a018c03104f23bf4198d6cd1df109e6209822910aa5b3c78c40318062000431985c90b96171c7108e151c52389470e84132a760db442a85ed0d66381c44382a10ad6382c38583430dd9078e0008633296a148c221851d003609e41988e2503c6035a1b6c5cd0b920474a8d969310ee385443189051c321324b60433183be3c9c6e096cd1e3909e600085230c6617342e485cb0b8e2d645af8b5b16ba1bcc230890513e50966000803b0a5218d207ec5291db9014e2e685cb0826113c6d68053008e177a02bd4bd0826371201dc00100ae372401d85291bc500ee02b8dc90002172413c8de704b237bc01d80fd068a37346eb95ad293103f613c8de701fa00ec12c8def0862015c6e480010b9a17242e58dcd2932210c42788732a3614142838dd70be6003c764878d095e51ac9288deb09be352213cc2790f4e210c42a87ad1be611c402b8dc9000217242e585211bde141428385ed000a10e213cc27900ae372431385d91ba255746c742799be617342e585c7030609e46f38471085615b42f493bd110509e66f981830b96171c01d856d110e2124a4c8dcc807737cc23e847f1bf6363c198803a84b3015c6e4814d8a42000207ec0571b92028e2938000811f1afc08e950680af023c6f182170ec203f46f580571bee053442188732d7237bc6f980a3099a1d6c37f86831af213c427684df032e379c9cf84711469053607e8deb011e378c02080572a2a37da02bc08f1bc6010400085191bde37ccb5c87ad109200ac6fd8625295210e402b8d8e805711f401540fd811e09e46f1408f80021734291851d1bee37bcb5c887710c6023cad38dea811f00046f98633120a52d404740a38b92171c0208625099a226a047cd8f0452379a01dd711039237aa01cc4730c1e00e2000c03b011e028c6e480010ba603f46f785171be637dc1b68deb120a379c34282291bf6219c6c740fd8076023c0518dc90ba61724927887311a249846ef40a38076023c00085d301fa37bc35a85252da637cc6fb88730eaa234407a94c71bf5023e00085d3011e145c12c80a31e4e0db4786814d2dc636f20a6c001120a3bf40a68e210ba61734a97843b10b1028e000808f0a2e09640a685d30d0a124c0518e251c2a0db44828e188147174c220888b0ffa220c42780012db6129c4828e470146394a253c5d30882222c3fe96db0d0a390a249c5d30002023c28b82590d0a1c4c0a684a709263852253c001011e145c2e98905094e37041b68db4894f000402681008927174c2e485c71b623c04083875506da390c77a833b129e0cf40ea85b711ad09660a68001269e174c7148f2b1e5e0db478a89051e0a08a4b718dc48453172c2e3818d08f21fb4209408f829a00049a785d30b92023c1148e291e563c84019818d04b20cec72c4229829a174c1148e211e325b4c43e843b8ffa5b6c7274229829a174c220888310e65b4c1148e1c811f05342978001269e174c21d8f211e3236e43428497296a3be40fc85f9011e52e221dc0010ba65b4c43988d10876125c4db443b8ba61ad40a68001269e37146de8d932a9e0cec6cb414d80024d3c0a68e5905963b52066c0cd0342069c1b7414d80024d3c186814d0876174c35a85c90b96124c253953b1df9129e28084830d01124e00085d3120a1494b698875110a1104786836d1e4d11062e585c7088110ee2e986b5000237146de87132da621cc468852514a63702209c5cd0b965ac20a6c0fd1c96042e1658eca81fb147c00040a3898e129a000c14d0ba61b7401b80a300021b740a6803701fa042c209804b03925b747884413800214ca0a6c10b000200ec2e9814d1bc63bb46d6836d0e7a3b821b6c4c72d690b9602f805d10090536209810b004e00041b68dc108763894729804303923c4405685ff03de07d40a682e488770004085804103921cf4788436d86da10ec0218e4e8877028c2e9436d8ba618a4266836d0146192444c889d0086213c42485d5086611c472c8d971c8e5c447214413800200ec07e833180863732085c10b021a00ec332410b800200ec0858330814718a4051410b806e042a1b6c4cd0b650cc60868de28217043407ec5d30c5200ec6fb80a3899a0db42d94059815a02ac33f40018dba00042e98059014636f401b80fd1c4210ec085935710623c6442185830f4e4aa42ec84df1df9042e237847509023bf42718f2a81fb36f401b833108de11d42408efd1e5619140e48f0d0c0e137c08580fc8663174c9ab96d48147016400085d3014612cc198804b03f6146c9bc8db51e1200dc35043318966174c21684131b6a0cc470c442d806e01046c944138216174c2e585c7082615549ab842d1092221c2b5871709260cc436f8e1d1c1611b4a5d44938926364a2aac46f08fe11c46e28db109be191407ec2f901f9028e2e98059000212cc0518db50c0e364c02084131b8a124c23784711b62138e26f832705f213d42f280088927174c02084131b8a172c2e3883126ae21246dc8887297615ac38b846d1b49028e2e98037266611fc198884326ae1e9c2ec849309c638640518e1c89c7181cb7744b3896600dc0e444b38392010c6cb44939dea181c70a442b8b9a172c2e384710ada220c44387a7109218fa02cc001008a041c02c846f0856))))) (q (q (q (ReplayFast.packedGroup 6 0x14c7728ee9014736b429082291c21014e02980310c4a028c26680730866210c3d385f50d25028e02980310002028c216843910861e9c2ec8db90a3237020cbc0a30002387428c8e248147000429385211e3901ce00d80bb0ece173410682170ec2171c6798ced09e233d451a87c90d61014e01e80531dd211e46d6405388ea11c46de40038b9a172c31284c30baa000c427844f108656ca01ec03d000218cc923801a807b125c00080310a52147470e8f19045236e2018c01b0002140401e80310c6614a49238e21296a11bc13c8dbc806300f40188ee8807b00c400d85cb0b8e00f443a8851110a189c02980a31c2239a411480731b5a15b4a5e8045020e01840c18ef10932025a051c03d10ea214400d80010c664d3c92394b508de015a029c87510a200c400085290c4e39a403994bd00a63bc2039c01b08de11e44208dac807b00c42e685c90b965ae404785070a0a002c08985f10d66115442c885510a61ecc4438863007a11dc051801b009611e4000852908763a3c02c80731b59028e00d8e11269e38a201ec01b0002172c2e3856b007a38447038633269e38a4a5a871b1b26382c49483432a520d4403cd3e51c0500f600085291d1e00ee8d081771d9100c62e685c90b9600c4238803b0a0e1414002803c807717342e588750f5a2144424844d089e17a46ce40318076210c3d38030807717242e5803b2d72023c2838505000a17b421c846f08ea006c0008e211b7a3a64083804b046201ce1a28921073e09aa01dc87510a200c62ec86270c1a006c6de8e751e561264420401b8076006c03c803100e63884b5c87ad109223ba01ec00b0bda53c422740318062078c000803d0a3201e400d8e1d1e3208a401c84711b723c8424c819680630004018803d0146179428c85e300f2006c218803b0b9a137c17c86910012054420588cf0ba207fc70e8f191b7206342688adc83ff028c01884df007a1a442f185e505f20024205846f00f2006c01d80731c421344b5f41e380e63bf20cbc0a3007a178c01d928304b101ce01e80a30b76006c01e83d3007500f60188079003601cc710803d08fa11c423f8e291c2a5c446c9403d807a00ec00d807900e6389426781e30b9233c201ec07900e6388400d803b007a38a431288ef10861e9c0cb8e15085617640c18a011b25065e03c80730076006c71284cf0062137c0cb403d8076006c03c80731c4a133c71081e30062028c2e685cb08fa00f470a809909be33ea039c03b00361344051819709e201ca0cbc079003610c4341852c80e700ec00d81e309a2028c01884f909be090401d801b09a2028c6bc819700f2172c3ac8d2f03fe01cc5b342419af2065c2e482170ec251e4992809919e22b846448a3f06fa112a0f1c031014617342e584ed03c61a0c1208d1e807b006c30f803b007a11cc3078436806300ec1c2836907be5b04427884300f2006c46080311bfd0f7e1c2836900f2006c01d85c90b8e3c4470c81df0b6a227442488c11c8d0e1605185bb0076006c1c283d389a2028c00d803b0ece17342e4820d042e1d8469085c109da13c412c8d37147e11f423f935c870b00ec00d803d03923c32051c5c703c64adc69e407380761d9c0ef81dd1e0201cc9bd4079870a01e405180010b96171c293852106d2164c2ca8777044a4d6c696438580f2028c00085c90b8e149c1b48d34842b1eb404740c1a44a023a03cc03b0b9a172410a803511f201e41c28a4b16e603046904385842a028c00085270a425e244934079842a00d405181350036000427683850a4e14841b48078870b085447c8257006a00ec000852108264b543b7948a842b028c09a801b0002172429385211af20da41c284ed09e2065c03c8ae10eb234dc6789251042a0df464440798b964e342c980990eda33bc697807914790e1605180010a4e0da42e685cb070a026468f43858146000429383690b9a17246904369803600ec26284cf1e21028e05181e3026a00042e485c70a420da4120838509be15342a78777044a165c69a43858146078c0008521026a0da412085cd0b8e348a10ac767041a0854217847d095109062e685c906da137c690809981321dbc120436d8a9a0f7c2a7436980361d9c2e685cb06d235e468f8d2f0eb2333c27684f128d633bc51e80790eda1e748da8d312df21fcc41240799af2172c66787590ece083410a821726e6249cb7c87f315be4dec23e807886d3172c2e38d2c83c7006c268803a82ef00042e685c90b96171c293852128d649446ae8d4909da3402050c063282d01ce01d801b007a11cc2ee40319ca60284723401b803600040f18633006211bc01d94ad0a4601cc0bb8e5905923b520bbc0010a52120c23b8d931b62241430e4073800218cc2378523295a14a47108dbd1e4e3cac050847b1e1a241477e401b8002078c319803108de14a42e585c7070a219c28e86470a46005c00d84490dd21ccc397872903661214234946b12a212ec4fd81770a7e0da41b6800100e6519404083d31d4511262248030870b078c01d80010a52148c1c282cd1bfe02847294441800218bc237866f0e661cbc3948469139509063b68240887711e40878dac882717242e58b770eb20304526436d8e3e34b20ffc5bd038e09440ff42598b9a17242dd8b5d19fa33c427880c1147100c601881e38c6a00ea018c2590002) (ReplayFast.packedGroup 6 0x26002800300363bf401e8ee8800b00240028041005611fc2e585c7031a15b444388490c4a10e2015c02b00b2365a015c02b00b2014c00280090002172c2e3862d00d63714247862f00ce36940c789fb0076366c38588b32dca15ba033c06700d70014004847f031a0252033c02b00b2014c0008dc5091e27c2015c059000a00ac0c68d97059636a202cc06700b2006c029810700d6060c72c802b800a002402085cb0b8e11f4abf802a80cf014c00d8067015a2a4a033c0590036014c00280090082041c0358183012a11f40e48f1480b3014c450801a80a7000c72182cb1d8900260028003003600040048edd0c66491ca5a846f1b62147419840098012006c0298dad0073041c01c405380120014000803300a63bc43228e3f00ce1ccc753832f053603940138e8322aa1fd402c884f088219a2033c03b0001014e0048e3f00120014241805300b300140c685cb0b8e1fec444856c80a715ec19a8ec08013006c0298000800b000c00d8001000a00247088e1500a718cc01ec489248d0026002800900e6006c0fa800100ce006c0fa803527410026002803d0036014c013805900f207bc004893c80f30014029803500364e8402cc01b0002029c05680a912ba0d2c8d0852100f2023c29180591dca0304747408f806a17242e585c70b2a2ddc5268d5d1af2357c66f87592422358a03cc0010a42006c2e485cb0b8e07ec47c89311ab9014e0298073803602ac00085290579014e000805300cf14a4000852100ce3b9418a8345068e3a3c753803d0036012c08e86bf011e21f440d82ff06a604840368e6880cf361c00d4053807a006c01384a0807b000c07e8000800b000400285210036043400280010a3200f402984ed000a3894266868280a700f40018e151aa6001434680031c2a172c2e384df08ae38642618d2c8087238442f85d4807b00f46c9847f0006385400285010b9a172c0218cfb09be38640298cee808700f46c9847f000a17342e4869d007a364c23f80031c2a001428085c909be38640218cf100a713040cb40438a1a001201ec0031c2a006c01cc0452d210016001801b0b92172c2e380391c3a3854029806700d6060c0218e2908fa00f42b680050d82220a021c0031c2a5c446ff8e1900860722033c0391c3a000c70a85cb0b8e10b46c9806708fe38a4039848f13b615aa033c0391b2610b470e847d007a019c0c98e0a80d71244031918280cf00042e485cb11da210c91188730a0e023c0898e0712520d441ac8078807718bc050403980360434000803b0c5e01ac04b819308fe00e400185cb0b8e52644218849109e21cc443856b0e16019c77c80a18c8a5442033c003003617342e485cb0a0e141400785f30d6612bc0508eab1d5e019c19340a180020d1c9a5403b80d6025c0c9847f030600e401d801b009600042e685c90b963c8475e83470a4e526408c8843109e21cc2838505011e003c08985f31d3e58042578ec912de4d8478a40978076000c02980a1012e3c14248814c812f028401d803900a6126404b40a1807600e402980031b8a36c424780978086000c00d814d1b8a36c40338327039236d2033c01f00cd01ae01d80a108de11fc00d809700d63714083814c80d7006c0868003003600040a68db100d6007c05680ab292e36d46cf9251014a468443282151b4101ae0018db1004e0004317801b0096019c19394970e422494ba184e70529019e03580671029053600d810b84622484a1182e5282d025e00d804b00063be46dc810f00c608c40138939012d028601c80958b96171cabf9498807b172c2e380730ad900e601d80010b96171c72c8e4b007a365c01b847f00e615b40c980390f5a149c42495151ca501ce2e485cb1106221c43988490a0a17b421c403d8006390c247801b009600f40f68063299208c401381a509ce103201ec0030036041c7218491014100ee01d801b000201cc01e8347020a025497640738076006c02bc035124100f601d801b00960e7c9e0801a807711f4000803d1b72365ca4c884310e6023c01d8da0807b11f430f85cb0b8e00dc21c8843109221cc443856d0306064c0188039800217242e58e4b1c72141c04781131c663b240bb89288063187c01b8439108a1ea4424889d108621cc00d80010b92172c2e3829f035a0c5408585070a0a044c2f896010a4e199c0ea86990b6a0b2c7684003888a00c401e800300e600e419f80570f4e210c0a68db911da3c820a6c14d007201cc2168003007a111419f80570f4e210c21c861f1e5638a41148dc48073000c01880010072078c79085211c51078e039860d0f4e210c0f18471006207e4a4c8e4a83f301cc0f184710c1a1e9c421803900021484a4c8dfe83c700e401880011e32028e2908e20807301cc00180a300723caa051c073000600e472c8073007211c4001801b0c5a5264215884303061e9c3138e7f1cf901ce01e8ee9000200c477280a3007a3ba40018ef108ee52f40f1801a80a7043400d40038caa00f4018801b00a607fc7728f1908e2126400180731e1213340fc8f1c83ff014c00d8499108200c4000851903fe189410684cd032e3c9c73c804108e253c4313420d8002146424c810f0caa11143b3820d042e1d842e580730dfe090451e8d2f27b62f720ffc01b007a39a431381e390a6218c02c926280a7195401e80310002)) (q (ReplayFast.packedGroup 6 0x2efc24d415382a2009c03286eb0a8615343be877706da148c2e0970314f21a3c377815282e705cc87d415389361964364406582a20db429185c12e06039c0ba84f3264a026427694e9096e01940ec80d102a505ce87c90f5218627fc8534153876a4812032c15106da17042ce80e702ea13cc369809909da01920a8c519026f35e45a340e78a9e154c28c88d481c70ab417840bd89e60bd4014c0bd00521ba437286eb0f4235e427992830a32009c0608a790c2e4b2407182ef068623dc1f040e38ce2047cb2a8d4e817b095ca3940298da6026427680290f4235e427992830b3a0196060969d04c6039c09c83f3017a34ec6948a47037a019205ed727037a236c3c58a431a4a019606c8972805313b4014825128ce170427980bd0a3a1b149a5849b0a8e0ecc1dc925d2aae08140328310817b1704040d58b06d900a6014851924a202042ce83e901821b4c04c80bd052e30ec62d840f18a500a63c783e901821b4c04c84ed005213ccb0286fb043a154c2a8844508be1c8428087b706e202f47aa80e3026e20f41618cd919a2250c61d41378d3e03043f3886f09ba36241088a15283e288a014c3e901821b4c04c89c1017a00a406b40bd95862ba44ba8ae080531e3c29a813902a230ec62d839702a620dc4618835105220f441987e71072237c4118795046e14d41f880bd0b3606f42d4929f0fba07a49c8841f0a021b4c36a8135026e127405d92510a62142443e88771036218c255817309e61f2c16386970ad24efc0148c8c82e7135441a8829107a009c27c8489087a10fc2a785430f76279c0b382a705620abca0293bf182502f61f8839702a620ec464883d10de1f1c3ca8237013214d469b817319e213b4690869f09e61ac451f865728fa4ac49bf8d89017a527c43096ac82e7026469b839702a615a41ce415183aa335c6a38f7525ea20f441b87e71066230c69c88b10b5207a494f87dd0e8604dc35a927d13d102662dd809880f75a6c03d8783150105360ba8c74828b4b2c17e41438c6212540a194ad000d050e24a8677092a18c44fd83670e6a1ccc2218017295a49fc3208fb9066605ec0a184bd2a7216342ae8900828705ec199923909f20444081800305d23bcc0b54141ad465a9a09ec1050749000e18a80030651048620c87a2823b0cd419b86f8820f1e242f04101862a258207ec2fd02a2126a07bcff91d0903ce6d996ae800306ec000882f077d03961aa828a815302fc16880f71015014e08080531fb2014c433849728f61cec18c890e80a704040878867092e012407980530a4602a428b94b524be03f4315861910f603948084053892e041c029947b0a5d014e08380f30202125c0878a4f10ce0a3c80a901100a652dc07e410781e6040428e80fd092e219c0878a4f023a041c92f411d867600fc1658e9d22a9041e19d810f10ce0124083901729220b048ac41078ff222dc389833d0eaa4054a48830282030b340808517020d044e24b9362820f0404083851d01fa219c86f87550e760c646a341078a2e134c86f41018176219c08394b50c6603f416690db21c2040448290d70022497a083d4b7092e03f40878a4f10ce041c16690da820f1ceca5a925f092e188c21386b5059a438418c90a319ee272431c847721ae241493790d909aa19f43d784aa820343642658fd881fb465c07e82cf203103f60fb8f97021e012407240a984be02a2079d055059641e2072d4910b010376b83922b03d5033659e8a2f039a57dc30b82b118f103065b6869716e102de10d84008153148c0548e8b016d02a67b880490a461cec08080c1019a20ac054810f092e0b9c292919f013a017c28b82c5036226b48d18257061e01aa066c717216d0306369873b0da63a7419b837718b102de7fe91aa81530a4c89d40a584aa05cc35d40a38c6e0b52050c2990549025e389803f067618ac3fb87f90be222dcaa7409585ae5422047c48f0ced020e2958363143d019603282df01e5010e9ad8519087212e43ae884d0faa010a03cd65505962adcb2c407387560882036cc6d207a11e47a4405d80ba13aa035ce890f6a155c2b18d3080cf3f14265905c808704f40a0818d0085016602580cd07a1014e01f862b0ff61f4c3fa88730676142c92785a924a5010e08a827280831664ab2403d848e1e4c03b8567073245349d9819d0ed2084c107942480770994177403989e602da018c733077100ae16d82b2803700d4177400f85ba582a005c1a1033e001a000c0010431002600087aa800b0c1c1194003878a14e2000c0530006123c32280010c5e19ca001c00500063bf40158039000a0004004803b1e563adc7278f190286388400585271e4d002e0028f191d6e050c710848100e2006c2ce800b015a137c01892cf0f81002e14f8481006e17342e485cb007a23b40d68843109a211442788730f7a1ea42838505001e002c2f985f1010612bc8f583911d5d00f60218f08807700147278001007200ac038800501ba00ec28c8f26807700ac0028eb7001200e400280011e56120426694f7065e028a015c009007200147958e4f0076006c0028f190056388402584810062060c0d381a1028a17141b7806d1ce900ee00280010146001447681ad10860c5419192231d32081c438835127ca39d201cc0051b7a014c01c801a801300140008ee90c660022015d6bd11d9) (q (ReplayFast.packedGroup 6 0x13ec1e4953114f500c600089f100620d1c24a852c80630004399934b2ade50e46bc80308003009c0c987330c5e146400085c32872150c25a89370a4e27c450084fb037b043436c40018e66064c0608263046e27c41b886550b7613b427985e50002284c4aa8f590d3e55e406c81f90cf234c469c8d47037a1d0c94e878b13323fc41cd8c8e83f327c4399826314263ddc27684f312aa108c7ac419386d61ccc33b834703f22e0c01383430e6618bc0a18a0100a219c4063819304860eda0b6c027009a05b20fcc143068e07e412897050b8200045a5846283f30434399971f0c5e57f42478347068613ec0fc82130b7e4a545424213804e5dd4bb780c7076d084615480d682eb0e6c0ba420d82aa09ba101c0a7034e361a0ffc3f7052d07e611393c683ef0b2cb2a41ed820a0114a068f7e83d7105c1e241e9814e4bfa084c155021105462d7815083c71a2c3ff41e19cc6341c03a414d839605320eecb8716f1007600e80a7279107664d088f2839f266c48341c3849e071c0e18892839b04f400341c3814e08020e0c41920ed05ee3a7817a834f00d40d381a10ee504de0aa8035040a5dd40e0899d0a065bf2044c10d006a02243e586772c8a120c141408995d61cfc2b48088818f5c7c4b840a7821a5b7c05381f506de04dc92280c7015607eca3281c909f504de06381f506de02ac01381fb0386029ca3284fb01ce1b8422c95090391029e09b80c703ea02ac053801f02aa012c27d8161076a101c0e4c289066504de0e181fb026d070e0fd81c3018e05540b087270771070e063946509fd06ee070830a828f092c0a3803507c610420d1c02706c103ee0aa81a301f5006600c86768363148c10240198932006201ec65f00790496082812481ab089406a4193844a064a0bec21d02f902d623480b4815f0414976402b815e00aa0d6c10f2d2104a611381288357184c2894119809604620d2cff5093d02ce10d80b2833f15e40ed419d853e18f20cdcdab0919064e0e18608831f068c365417d845a14ea036c06d135505e6234828480e701cc65a4129843604a20bbc26909d105d62b9834c82e700d41db4167817e288a0a9c0c3018a285a0a8c7d1283a08443f188a482832a1c544865d14fd04feb36871c820305045108b9a81fb1a1c3458234813b4b2c07e4095a64a40b200cc0190f3e41da00cc10f013a04fc7dc89b1004e249c27c84bd00321b9c39996092ba602542754019827e043c04e89271f7226c425e84f9004e00646df8739012a193200cc10f0032128c04e813f0406249c7dc89b1097a13e443381a92b323d5c41688b509ce08d42bf81010ea504fe08784fe82030f1c17940f38d6a14dc28440e7ab9a1a94354895081c7120401b86251002488c42588b9086e1a64b8740cd890613da02ec4d30181012602e80488133224440e87088093125c02484f880bb01bc83b4049892e012401380cd10ce52b42fd85fd0c664d8c04c8149130a0c6c0ad81a90e761c5462c8101039a07444c684bd00b902669b194ad0c66219c06480cd009202640d5803504c10336a5a86ad09c21dc402486330c62496c087809d00be13fc97d85c10bca56d429294c30362591461c80cd07ae3322066c66109961642016c02725fe02ac0f781f504d600b435e82db03c103261a787150e76242205ec03507f50286b2282cb0479026692d805d80c6017204ac9851a1d020624180a080cb0b64199404380c20b9a014d73f248a00165008006800313b4000845f08ba0014b0286e70dc61bec01385190c2e15443909251045a1edc27492150ec60cca002c029000a04dc29380d68053000404c84ed026a00a4b3e8ecf1ff602c42a581bf0bc6151c040402f862a0ed2014c02f00520004244800509e6370c2e080d0805f0004002848907b200a609a8001092202f2002c0010912117c27687212eb6124404c846f000a00bc3d08d792506149c90a80292a3a010c51394930576102419a8de11221010e3488ecf1ff602c42a5402f8692000424884f3004e117422f802f01a228bc37586e506860d1c30b86d900c900be002834911f20eda002c3490002122422f84ed0e425d6c2488027013211bc0bf870724a2148428c94731af202540ea82010e96070c0e2894907b60324700819b005e1d740028343031a010c44b4095a4a214642f3876d1af214841a48001092213cc22f80d1145e2cf436c834307960c22032cb3d019a073c47b898d2ea100060a884f3004e019437585430a9a1df43bb836d0bc6039c1168225264a55bc0bc800106860c4c1b292c901c500060a884f300ca1bac1b685270a461704b8180e7264a02640a9951d02ea0304b4e80270a860c542a6877d0eee0db42f1859d14f205f411281670da613b429a846f02ee1a3c1538095031e45d40b9803f01e600040cb902e81e70b34804400181821afc079949507fe21f43ea881b027e0c041dd81931a8e349c52283e519760364000419383763c7c6a28d3b1a52291c3c887470e0105ce0b982d90805025618a8249086a210c3d388730326289404a905f03ba43aa04ad495218a414c865862524f2045c58e90a1012a42fa0cbc0bf14861a5c5234193862a539c145867105de0ab41f0891124f222fa0bbc4ed206d054e0a880e702ea0264276815302ee12e20c7cfcb059a41620bbca792e060db429184f30dde) (ReplayFast.packedGroup 6 0xa408d406d806e10e2014c0290072513a014c06f00fa00a403685af10d6162a036c06d0d2e2d4a036c3ef00da4d1203ec02900fa00e401a806f0172040c06f8a7516ae0e4c0ab88fb270a2e4c2ce855b16fe1ba406a4103802a33a206fc02900de00d401c8a710206037c39f8acb14d64d12081c79b0bc222bc41f93ff0b15037e037802900fa00e42ad85670d3233646a38d3310d61ba42ce80d58d8614aa05ccb2f164a2f343ed8be6802b00541f793450b5e01b62d580c0802b2e4400a87db1a8900a66a7810f000e043401a810f00520584126933500de098c70080e08053058412681d5062a01f4087806d000206dc086933502060ccc01482bb144e524c27b88030522247c1228fd48053000403e824d25c211b490381bf00520a24821406d821a093403e810f00da4cd497087e48167126c27a409f807214f2043c035161a35b42ad8d7c80fb353c03e84890286043c04f80b3024e5c0c043810d1042134c28b8f68810f01f424480b3024e021c10e97030286037c39d84ef04ce1b6c06a8603021a0b6421f850d096e02e2090c57528aa0e2a059c4db013e0ec401c944f0d321a6c059409f876201f42448039021e00d4131800706e201bc04f943902421a5ca27855b1a65027e086806f021e01f400383710762122401c8535013e021cb818121289e1a5c2c5870d0a3e145c47d907300fd049e1d88039006a0dec04fc06f00fa043c04f8173000d048601c803504c6335469e88fb0ab634bcb81850d25b1046e037892e81fb098c09c80c081c3035c731818d0505037e06f810d00de14a4087803501c203f439f82cf19fd03f60ee84da81c30434037807d0912050c01a8e6305da038437483af0d5605dc3f240e180de01f42448039006a0edc992837a81bf043429481b08167156c6b6407d821e04340598d4f1c461f2c03e84da816700e4a2787cb0aca136a058c5bb0049022680286fd003251a2039c5bb29d212da036c6cf0245009634882f90972478405881bf003e00940cf403980720bb4039810d021e00e403684f30112398a039c035021a00e4036872b1fce0ee2036c0b3021e0434279803909e201b412d800701be5a9420a80e10f9601cc3b282c92c4d038625681e30b9d01b6087825b021a58143ce84f309e2050c2918f85270e0d5c3e5806d059a09c4252911681970b34063c8211a9d02ce16e87e48107542428f974280b319444a240418156066417686a30832076a010c359082e1064485401597220fb46744005800a01bc010872d07520e8c020801902861e7c0138531040e016400a80fd056a0b7423340158106050c0208019004214cc29883a3245a009c20b82ef0a820a2405980c7002a06fc17183eb29a2543479c4015804e14c406382890a6604ac62f8181002a53440658f38818f143c043820912d102ce247802081070e8c1d480410032050c0108531040e01643358227025e0bbc04180b30c161d8c0c885868167050c00c804107460ea40108531040e01643cf808305de1cb401384670d5a13ec941864e810703f46f2405980421cb43cf8027126a24ec3a7822501660b7411a40218746010400c8143111e050c00c81b700de48b49b183a90746010438581010a62081c735828301fa341c1dd80590106008409080d681073e9c1658f6c80b33d6c1658f8680430084914948f0e620cf2020c041000b48b4002404180820ea404180a7088e0162041c041003201bc9168a010e5a0ea40a1879f01064a0c2dd83e7090a031c0708f38818f0f9c141811b018e009c0bd81871269046e08081d300f5031e79c80fd01d1020e020801911e20ccc037841707521e7c0138083037653440f885bf02ba13fc04d80950a8224ec0a2866d04fa0ba2041c3a900823ce407e80e10ca603a2020c041075248b400c8143024e020c0b183a30a56081c6bc8a010e5a1e7c0138655023613fc27d866b091e07e4819864b2472031c10987e100fe06ac3a489410469084e6158c0918ae288c5ce880d18a9031e17b80c683f311a42708466823735e4336806f09fd020e053960080834b2421480410cda13fa020c79f083a086c21492c90032050c01389770b7236fc39c811b0a56020c17e86f7008212c427d41bd85ba0f0a0c9c193037a1be419b8f4a837b0cd419c8f6c8327035c3d2833b1ebd031e0af832a802f007c00b9566812b03c453d4019818e280404a8019018f00040034095845602540ad933c812b000424c81b28003000401a8aa506d5000604a8001076102560c983bd00031ccc99e89f1092a06f406380010326025403780d1206502560de83470a5a1ccc06386ef0c8a190cb8f86e5130227c40fc9307012a50cc1129531079107e64eb858d042506f639980c70dde00040de81930a46170c0fc85890427106417e41f9aa3a1b220dec0c7000227c40c987331af213cc27684950b765c7c25b80d10d91031e17a89810c5e1ccc9889077000227c401381932ec60edcafe80c709de06f420a923f05da009c7339331117a2cf424a83d8813b0274507412185963d2a04eca5f0ace299204ac0270c5e1b9430b86450c8650cc20c8144800327c4247800080630344141400193e21ccc1b88655000200c46bc84f309da02541db40318e6600c428e9439264a14341db83050e6650e44c089f10c5e1bbcafe9307044a08b4090806f013a)))) (q (q (ReplayFast.packedGroup 6 0x3b4c6514043800e219c24b807d0e76010c92f80530a4a0c3410f93630a3e06d44d6806b17e20a3c2698092801b1ad431b84770a6e03cc43a87ad10a200342fb404d87e601dc09c804d00ee04e41c6823f0f6106d612b81c3001606d2066c0cd0245070e02481a9259106560f38194834f01dc06f4141a7d6353a09fc13f0281016e239805a803f11a400f419782aa0f8a04ac6ad0129054e0aa81a6815308e405440e38532038a062c0c5032d033606682ba8137026c19940f782a6030405f80f68377004487240ff8d3603fa0d8c0452acd06ae14083fc802b00543924031802a00c204ec0150139040600a8100804f009c0f6414d804e05320cfc0270f09054e00a8152832f00540cb40e7804e039a0b3c01502cd064600a8aa68077005401d417d804e169a009c0270025026e00a809a82f7005413f414f802a053a0bcc015056d05ce00a84d882c700544ab415d802a28ea075c02701d5055e01389ec828b009c4f7413b802a1dca09bc015133901ee00a807a8263009c4f3412f802a4bca095c02712bd049e0138e04823f005462e411b804e072a08ac0152d39044600a82b8821f0054178410d802a282a085c0151455041600a8a1a8207005450740ff802a290207bc015148903d600a8a2881bf005451140dd802a284206ac01514c9034600a8a308193005453040b9802a298a055c01509f5028e00a8a5e813f005452a4097802a291a045c5bf0385020e016804b053e0042040c923014101f6294805280df0b64143403f802a13e2016c28300fa3d7c01680d706763e9c037947b0102589c01f402d802a26740168e6a80fb01bc3e58e6b01023ad400a807d1ebe2c1ca5f8f991f3a130c4e3406f88de00fe00a80d103aa02040258f5f0c4200fc7d0806f03f6035c0418fa70a463e642b885c10a32513c7cf85670af9020e7af8081009601f404b406f9f42005406881371f4600fc2b8806f1f32133413180490ace35e4a27406f802a2c1c735403f810201f432d8015013e3d7c32d870b0102012c00a803f00de39ac7b98b070c723e647d096271f9e1a646d340818116028c7af8087092a3e642378fa100023e9ca4c88430f4e0a0c3168421091e3e6c00a8e6b04da02ac03781e91ee6035c93c89e3010214d47cf8f870262020a051c087092a3e640008fa7050611bc7af801515e6027e06b81e91cd5022e4728f8e810f19dc042c0050091020e2378fa113c611447cf84d50da200547ab84fa8103205c08a84bf0d6e09dc2f7407d9d865954037c283008239aa02ec0af000d013e19a831f1eb5013610781e48093005417a4033802a13fa008d0ed00923d7c00884830286012a008c0330a46004401985290c66491c0278fda8067050c879804d21de1d5401990ed002214bc87586b500923d7c025895b01ea347446888d30e761e9c3d49707051a439c852865101064e4a026c03321d614940a1804b0caa43cc35a90ed00923d7c06b805d022e028c87340338066147c06b40338066004487680491ebe04d428e90f30a2e43bc0378fdb009a120c1b3804a80df4d3c02e40338a3a439c0a1804b21da186c0248f5f0a3e035c01982a121a6063428b90ef08f20044879895b26561d540408d1d21822b6c85296f510e101362ce875503be08145b2401180923d7c24a804b00223f6c00a804d10020bbc16982c70bb642d416c90a4809b013402484950912439c02590ed1ebe215cb83851721d501360088fdb21de134c24a90ed0912439c02785290a3e43cc4ad90eb0eaa14dc6a397031a65004624a846f0912439c03790ef002a012c30d90ed00923d7c02685290a3e43cc4ad90eb0eaa037400885372caa047c699404da1de012c87680491ebe035c019818d009a43cc28e90eb022e14dcb83894b10b221543ea87ad0276168c283404d809643b430d80491ebe035c01982a121a643bc02686d30e261d54040932b0a5e429486081310da20d64438949113060c5428a833d0a6a5acc468406f809618dc87680491ebe148c87985250a2e035c17590ea80bb43cc02590ed00923d7c06b80c901024cac85292ab2181013e05d90ef040a202402e404bac86409c00a804b236e0134a488e72809739cc87880ab002a52440689263009607547d280d7009e4732034c047020a042c04589212acd00b6025802c80af01a407f404185b20a1c020404f8c5a0a8c401403980ae07d40f7813c806b0d1c101402986b63c1a00fc179057d005600a801f00de00a401a8388803f01bc014801f145e00d401c807d002a098c060813901ae021c2c58085007201fc014803507ce01bc517810d002a043c1ca87e5128e157416e82d90d86013cb2a80f6810b21ac042408780de00a400f8035002a00e4086859d0b860214731839511f60ebc9fd9676803f00540378039003e167404288fb0b15021605c8cd2803f01bc042809f021a007c5488086803f0434102815f022200d400a8263007235044e685670aca156c6a38cf91a661bec288801f127d021e01c806f010e162c05cc8fb289d021e01c80150d2e4b62042c07d002a01bc27e407d802a01bc0148039006a098c61d8c5500fa02142d28157270a167462c855b0172314203eca5918760fbc62d40158e5600e4a27801500de162a00ac07d06e24e1447d86f10b3a167c03780390d32021c00a8d7701731bec0be935a80fb) (ReplayFast.packedGroup 6 0x3e40a887c5115202d43c48107047601ecba0846f0012075405e849100de04840578535092e2804bad964f086602842d088430526026a037c1d52a3a0024a17828f074e01ba05ec59d062e2fe42ac85670c022fcc54589ad08be02440a640b5809248b40248005017e00240ea80af1a9e0a3c1d4806f80de2042059c0751cd6063410840b182aa011204fc09f0ab20352056c3a902d501fe37a807e8147353c086839908c9026ea238fde812711bc0194089823a23aa03ec15b02d501ee12380ea807b00f45c84079883207aa02dc239046e040a019c0490f9600cc385867700b6028403e871880df0fcc0b5406b81c6176a033c0ff014500ce2b88049004a00ca02bc16102d5011601187ce801301940048f3880834b240244035808a406a004c06b00ce006403780490832105c1998041006a0b8416f821106ba01e40998e6b00120ea41cd83a7242a01d424d818d027e39ca004c06f06660b7c0338049082e1064170835d00f204cc035801900ae01ec90a864b00120ed404480d31fe20a2a004c0090165022647c80b280f7019c03780350092105c19982df08320b841ae8079008204cc73582110742017c0c6807480f30d0c2c2406f8092008c73b80492592015ca8e813700de39fc199801300f101be00582110b0239ac0c581b300bd01ae024806f00d639fc003406b80de01ac0d98497017901be033852300ae01246bc806f074201e632580aa80df010403a806b042239fc735818d00bd01ae294806780920ccc005802305c20b7c0338419082e0176001809b02d5015e19982df05c201244568f39015a5b8ca8e81370016001c12789170832024c05a95390401013e2b8865f1a9d002e3538203001604646c3824f0399002e0aa8255001604ea011c023038a5472011c04f000e008c1278b85027a1db40cb83ce8047013c003805d0cb2095401183ce809f5474035824f014e01bc03d816b009e23e41d0841900ae0664041800303360d2c2bf800107ba3bfc09680db1a9e513c2b880790cbe556a027c07b02d601bc053801d049e01ac09e83b50106122c129835f02fe14e477f80010fb250e48b3804f19b9020e16d833280f701bc19982db00de106400e848b074e0e6c0539513026e060403d83cd069a1ddc28c8083250600ca041d60302f501eea8983a7073604dc0c0841b08320ccc0de83430a9101be037839b28521db4199955325064d8440c80aa80df50a43b6824f0ef2258c1e29283066603c4055406b804a1e7c3f483a3075a0ea4101806f049e0074002807b2a2601aa03dc333040605ac02b819905b6122c0019513026e06040bb8d1b006501be3f483a9040605ac1d683a30f3e540c092806b0666105c0cc800500ca0b6c0cd8eff00be353c027c0db2caa0674136804f1e9501ae1d4816b07461e7c00283c912520692033c329069e05aa02fccdd04c501360969238807f50bc012c009259100368d095cd0c09002600483ad07460ea412e94672c0a098c060951d021e001401281731e72163c006863b02ce2042012c3a904ba581401f8009075a098ca33951d0182043c0268005022a13b403d8024809b125c29280e0804b126c222800d004a315c06f813926ca313a012c1ff009a025a006cbe703fe2e72004c00928ce5472004c03f1af213b41d683a904ba1e84004814328ce24cc29185250a2e10f40128fcd2b9a3e140ab867b0d1e01bc24b800d0106353a006c489092e175c033800d066a017a006c06b0246121c213811701963d8c7b6861b001a3bea033c067035a0474035c17907f201aa004c03f1af213b41d683a904ba00240b9800500f7126c29384d71f99002601f8d7909da0eb412e87a10162289c1ec85eb07b2289c01f84ed075a0e8c1d4807b01ea30c45508c61047e03641ff816902821efc00481b903ae090c59a407ba9260f64513803f09ee13b41d683a30752519c044818d00f5022634a8aa280f706240c2807b011203741fc810a8113036495887bf0d2a30cc59b83ff03ae002203dc335165a0fe4631403f81ca02ec04483ad00f6519c12e803f1266039ca8e9363039254c406687ca81cf192ca98864e81cb097401f800501ce24ccb029467075a0ea404487a10a463f347c28705020254c426f840501ca00ea080c25d075a58142918525000a01ec1d481c30246040433a84830f95070e1d6936328ce00c203dc3ad00f64d8c1d4802d28ce06d608780c081130e8c04440558bb6015468b41ad9e66132c7a8405f8022019c1678efb00be3f7c4a58fe28177001433b405b8cc6353a029c039000d00a61168028807300e405d82cb0932012a021c2cd051d00e602180bb00a60b2c21880391c4d014e05d804305961244029912d00b6462a029c0530b0102ee05d80391fb102ee05d8394821b327c1c08b0a8207040c34b810c828f0e9c0a341ab863a22520d3c1bb0eae43fa0bec291122105c6483876b039d03de38980f68273069c5ce410f87f20fcc62d40f382e200b2075c5ad03b1026e2128174812706ac174407d9af21704a8e406b9546042c03b8ba480bf3cd42658f64808b0b2c7ee4039800e0dcc0038043086201140d6837f015600cc01c817d01361b8201cc045002e04bc0d88e7f2b1221fc075805f051200e4245810f049e2e1409e876f038e009c231405380c20b64a9a801b002d010e02180070e82)) (q (ReplayFast.packedGroup 6 0x30200ac03b0061002e02480ad2e3e050c01a8027002a002c00e8023013a398a00ec09d03c1002e02480ad1a9e009c01a801f001e002c00e802d971a00f453a400b809202ec01a8049028601440058f3925c2012c055401f81aa0124007801f003a2e4a00fc143003e003c5c94015801a00b400a8049001a003c34b805f0ace2e2402b804500a100b6006802d002b1a5c00a402d8092003c0168697003a2e3a016c00f0d2e2e3c00fc05700a1007602b80448037012401480ad0126000c79c808f00ca006c93c801e801b00343ab801c80530124964800700520c140248009006609540038091005a00e40358d4f00fa223405b80a500860d2c02a80590d2e1a6c5014059813e003c59d405580ce003c02a4029800e0c146a78033000e00e4004888d00d6016434b802880b356c4aab80a2805301241c18029024101565c48697171900ae015802e808f0c540234051957605aa027c333062a0142000c001034d013618a92ac809702541994043828e05aa009c013066500de18a80e8805b0ccc076816a80570c544864029ae5a05aa013c3a702d500961558332804300047b3401f8002429200ec0012231006e00090e6802f0004879401180023f6a006c00121d9000e019800300560c54006801101f6007407d812f0116105c18a8017036204f403181f3092e1ae4ba98026802f106494184170f9e07f44ef8333002e4b8404d80aa802f0ccc05581c90d5a12440308917003e13aa008c00300560c5400881a904e90046001801b002e21fc19980030022006c00b800d00560c5479c82db030e01e40008315025a524c0da804c8037000c092801b001a00ac00183a10022223c048841703460eb418a8021015612440214021800235e42768073292603040da80c51fb5004624b8002801b41dc001c02b062a000c024800d0fb2004405384170042013c01286c700520c42012c02b0006012400880a7001a00940168d4e804b022c05384170042126c993927300b20d7c245811f08c5008609b816c801b000c00880a7009200ac18a853900420032008c00300921064941841700220094025815f0a4e24fc8cd803680972e0c36c89f9006f116c0554025804a057c2948527264e24fa012c2050db227e429193268023000c02484192506105c015831500220034012849b006e02ac4ec84e500f1011e28d93c9252100de1908d4e804b10fc292848906550046000800300921064941808b041a105c01583150042353c29c820b02be004424d9327242a01642034011800214e410680110a4a21b40b1807700bd00360258d4e8007012420c8047001200ac0018037001a353c29383208007012420b8047001200ac18a8003004a0e8c6a7802d00963c1c291804f93b202aa025c0012caa02240c9817105320ce48274047809235e4004802b006e0e8c6a7806f1ed20c5403f802c806f012400480031a9e59540058e0c80070124004802b0006353c01683331a9e00ac18a83b5082e01d448d400380920024237802b00060cca016c001006e5952001c183062a0b4c01685b100024e6c18a8223082e000c783803781b6271418f804a8007105c0d7816f25a24e6c18a822308320f0400182dd070d00b60009655037600b401b8046809b035c1ec80fc8043008416f82e100f1012e7a58299209d00ae0158d4e808f0004025802d00aa4292015c16b00920e9c1d4839b00561c3c0278341068e0584ab48063008e01a40248417022255ac00b807106e2125c02d8333015601340e4405b800206e409a8d7909da167428d805f05f204c4a498c870182016c0508e63065a03dc0ca404f805603bc024804f008a00ac0b5839b031e1c3c20c84170666052c10282431e720b741ea81e3084a017430181db0a320264248854e809f05ac0158333009201ec1d3801710fe3ce4050870f00e20ea402780ab0102026e2489238810304b41a1846a809f00041538d7909da48fc2ce94930182053c05483f9009e351203dc049092e1c3a015c02b02d501be005822e805701241d4839b074e106401580090aee00ee02f85710ace4a0ca27402baa3a08ba000c06f1a9e0124015803b00120204000807b005605ac1a6800b007605f4141407b80f603cc148832480f700ac19b81aa805700ac0a1809a805700ac0b5826d1a9d00ae04d8019066600ec0378341001200cc024846f03220e6c20b841900f609ec16d82dd025206f40ba81bf117a008c015409b9a9e0206004803b03ed01ee01d80cf1ca202cc2e28e6a80eb0b6c129400dae560032037c03b000d010e07892390afe046c595812a8077353c024826d001200ec0b583a700de0c14021403b822600ecaae806f060a020201dc06f007600640048080807700ec097806f069e0d3483b81c1103a105c79c8333037a04a416d84530a9206fa01dc26d02d5007683b81c1025e55740b282fb02e6018c00e803b02f501be037803301de014a037c305053a0b2c025406b94e605aa028c16b00ea398c16d8253014e3bfa01ac39b02d5003e0558049006602fc413806f0012003c063800902860014247833301e21ab491c88bd000e5c7c13d84bd082e10640e88ac525025bdc0df920f00570144093400f8066209c004800f091e00ea007c06f017e00242d08f3905060284015800f25c2057401a833305a601aa037d44f009201c401980bf0472) (q (ReplayFast.packedGroup 4 0x23e41d0951d00563ce429c8083006e00940d08cc102890036024800700060c1400284191a9e017c03b800c803f0124003800b00060064000801f0742050c20b8009111e054c0d481a11e7205240ac85450106123c0cf401f8d2e007602480071a9e00040018005005e003c00d8417001200b40278121009a57649288023008e011200dc049000e000c00285708027012400383a10006001413d80190002055405894e30a71001e019801300a60124003800900020e441bc838f0206088c08240138066014c024800700120004009822b062e0dd411180d08027001c0008103071a353a003c049259200cc000801b001e00740198001003e001c01c808d04560c5c1ba8b930026328200fc01d006600040038d4f00720dd41c68b0f00920074042972b1565007602080330002007400dc0070036353a00ec697001e00cc000801f000e353c01c808d06ea00740848013193d00765c780850039007e019800100be001c6a7838d007100760248b8f2e562ce200dc38f0071002e0438002800301240148419015a353c01380030032002c01f805f0002003403b801581721a6404b400d802a0082000c0490052000c05d8419015a024c00c800b09da009c02f803f028606dc000800d002a15c42b0806d10861e9c941951d1e72006c91f83f90d92) (ReplayFast.packedGroup 2 0x8015009200040038003000a1a5c00580c88003000400d80090016003c0068d4511f2030c5c8951d07e60042007c01b00160024007801700262e4200bc01b003a002e0038003003200041fa86d7002d002602480070016000c002827b2e3e006400084170012007c182848f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33330 : (runProg 6 (evenMask 217) (s33330,get4 s33330 0) p33330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h54 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z6940,(R u1 Z3 1)⟩,⟨(R Z720 u94 94),(R Z4732 u126 126),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5310 u84 84) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6104 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z164,Z3719,(R Z7119 u94 94),Z164⟩,⟨Z960,(R (R Z4928 u84 84) u102 102),Z960,Z960⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨(R u49 Z2717 49),(R Z6308 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,(R Z7257 u82 82),(R u88 Z382 88)⟩,⟨Z1260,Z5049,Z1260,Z1260⟩,⟨Z2083,Z5774,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6587,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z562,Z4400,(R Z7624 u108 108),Z562⟩,⟨Z1402,Z5183,Z1402,Z1402⟩,⟨Z2319,(R (R Z5872 u120 120) u126 126),Z2319,Z2319⟩,⟨(R u127 Z3259 127),Z6783,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R Z6986 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4816,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5503 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6151 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R Z7175 u82 82),(R u1 Z201 1)⟩,⟨Z990,(R Z4976 u120 120),Z990,Z990⟩,⟨Z1880,(R Z5652 u126 126),Z1880,Z1880⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4068,(R Z7296 u94 94),(R u65 Z434 65)⟩,⟨Z1295,(R (R Z5070 u84 84) u120 120),Z1295,Z1295⟩,⟨(R u106 Z2172 106),(R Z5791 u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3094,Z6663,Z3094,Z3094⟩⟩,⟨⟨Z594,(R Z4504 u120 120),Z7663,Z594⟩,⟨Z1426,(R Z5231 u84 84),Z1426,Z1426⟩,⟨Z2351,Z5979,Z2351,Z2351⟩,⟨(R u127 Z3300 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7011 u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4872 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z1758 106),(R Z5539 u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2621 113),(R Z6196 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3813,(R (R Z7216 u82 82) u94 94),Z262⟩,⟨(R u54 (R u22 Z1083 22) 54),Z5002,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z1929,(R Z5707 u126 126),Z1929,Z1929⟩,⟨(R u113 Z2940 113),(R Z6495 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4114,(R Z7349 u94 94),(R Z484 u42 42)⟩,⟨Z1317,(R Z5129 u102 102),Z1317,Z1317⟩,⟨Z2204,(R (R Z5813 u102 102) u126 126),Z2204,Z2204⟩,⟨Z3124,Z6722,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R Z4600 u102 102),(R Z7702 u94 94),(R u79 Z645 79)⟩,⟨Z1490,(R Z5258 u84 84),Z1490,Z1490⟩,⟨(R u106 Z2387 106),Z6015,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3393,Z6878,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R (R Z7048 u82 82) u108 108),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4901 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5563 u120 120),Z1808,Z1808⟩,⟨Z2666,Z6236,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R Z7235 u82 82),(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),(R Z5024 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2006 104),Z5739,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2991 u42 42),Z6539,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4188 u126 126),(R Z7441 u94 94),(R u106 Z504 106)⟩,⟨Z1376,(R Z5154 u120 120),Z1376,Z1376⟩,⟨Z2252,Z5855,Z2252,Z2252⟩,⟨(R u63 Z3235 63),(R Z6754 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4680,Z7744,Z690⟩,⟨(R u22 Z1508 22),(R (R Z5281 u84 84) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2479 u40 40),(R Z6060 u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3451,(R Z6909 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z6961,(R u1 Z8 1)⟩,⟨(R u15 Z726 15),Z4746,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5422 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6120,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z172,Z3730,(R Z7124 u94 94),Z172⟩,⟨(R Z966 u84 84),(R Z4935 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1845 104),(R Z5620 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),(R Z6332 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4000,(R Z7264 u82 82),(R u88 Z393 88)⟩,⟨Z1268,(R Z5053 u126 126),Z1268,Z1268⟩,⟨(R Z2107 u42 42),(R Z5778 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,Z6607,Z3068,Z3068⟩⟩,⟨⟨Z578,Z4432,(R Z7633 u94 94),Z578⟩,⟨Z1406,(R Z5187 u120 120),Z1406,Z1406⟩,⟨Z2329,Z5930,Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z6808,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z6991 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R Z4823 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5511,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6159,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R Z7180 u82 82),(R u65 Z225 65)⟩,⟨(R u22 Z1025 22),(R Z4982 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1893,(R Z5660 u120 120),Z1893,Z1893⟩,⟨(R u127 Z2849 127),Z6456,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4081,Z7322,(R u65 Z446 65)⟩,⟨Z1299,Z5104,Z1299,Z1299⟩,⟨(R u106 Z2182 106),(R (R Z5795 u102 102) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,(R Z6676 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z605,(R Z4544 u120 120),Z7682,Z605⟩,⟨Z1433,(R Z5237 u84 84),Z1433,Z1433⟩,⟨Z2358,(R Z5987 u94 94),Z2358,Z2358⟩,⟨Z3320,Z6839,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7028 u108 108),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4877,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1782,Z5547,Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R Z6204 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3829,(R Z7221 u82 82),Z284⟩,⟨(R u22 Z1093 22),Z5010,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1933,Z5715,Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R Z6504 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4132,Z7361,(R u106 Z489 106)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5137 u126 126),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2231,Z5823,Z2231,Z2231⟩,⟨(R u127 Z3162 127),Z6728,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4613 u102 102),(R Z7711 u94 94),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),(R (R Z5265 u84 84) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6031,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z6890 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R Z7057 u94 94),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4910,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5574 u120 120),Z1814,Z1814⟩,⟨Z2671,Z6255,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7240 u82 82) u94 94),(R u79 Z340 79)⟩,⟨Z1181,(R (R Z5028 u102 102) u126 126),Z1181,Z1181⟩,⟨(R u104 Z2013 104),(R (R Z5751 u120 120) u126 126),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z3007 106),(R Z6551 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4252 u84 84) u126 126),(R Z7578 u94 94),(R u15 Z518 15)⟩,⟨Z1389,(R Z5160 u102 102),Z1389,Z1389⟩,⟨Z2262,(R Z5859 u126 126),Z2262,Z2262⟩,⟨(R u63 Z3245 63),(R Z6760 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z694,(R Z4692 u126 126),Z7763,Z694⟩,⟨Z1512,(R Z5286 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2509 49),Z6068,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z6914 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z6976,(R u1 Z15 1)⟩,⟨(R u15 Z732 15),Z4754,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5440 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6131,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z182,Z3737,Z7133,Z182⟩,⟨Z973,Z4966,Z973,Z973⟩,⟨(R u104 Z1851 104),Z5628,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u54 Z2755 54),Z6412,(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4028,(R (R Z7278 u82 82) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1286,(R Z5059 u84 84),Z1286,Z1286⟩,⟨(R u106 Z2113 106),(R Z5782 u126 126),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3083,Z6615,Z3083,Z3083⟩⟩,⟨⟨Z583,(R Z4460 u120 120),(R (R Z7638 u94 94) u108 108),Z583⟩,⟨Z1410,(R (R Z5191 u120 120) u126 126),Z1410,Z1410⟩,⟨Z2341,Z5956,Z2341,Z2341⟩,⟨(R u63 Z3269 63),Z6819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z6996 u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z753 79),Z4836,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R Z5518 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6176 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7187 u82 82),(R u65 Z233 65)⟩,⟨Z1069,Z4989,Z1069,Z1069⟩,⟨Z1911,(R Z5678 u102 102),Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z6464,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4088 u102 102),Z7335,(R u65 Z452 65)⟩,⟨Z1303,Z5110,Z1303,Z1303⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5805 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3110,Z6700,Z3110,Z3110⟩⟩,⟨⟨(R Z614 u108 108),Z4568,(R Z7691 u94 94),(R Z614 u108 108)⟩,⟨(R Z1442 u84 84),(R (R Z5244 u84 84) u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2368,Z5995,Z2368,Z2368⟩,⟨Z3327,Z6845,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R Z7038 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z788 79),(R Z4891 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R Z5553 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,(R Z7226 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5015,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u54 Z1943 54),(R Z5720 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2958 113),(R Z6519 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,Z4152,Z7396,Z496⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z5827 u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6740,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R Z7727 u94 94),(R u79 Z660 79)⟩,⟨Z1499,(R Z5271 u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6039,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,Z6898,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7101,Z141⟩,⟨Z917,Z4917,Z917,Z917⟩,⟨Z1820,(R Z5581 u120 120),Z1820,Z1820⟩,⟨(R (R Z2695 u84 84) u120 120),Z6271,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R (R Z7245 u82 82) u94 94),(R u79 Z346 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z5034,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u104 Z2065 104),(R Z5756 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),Z6559,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4348,(R Z7585 u94 94),(R u79 Z543 79)⟩,⟨Z1394,(R (R Z5164 u102 102) u126 126),Z1394,Z1394⟩,⟨(R Z2266 u42 42),(R Z5863 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3250 127),Z6767,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R Z4708 u126 126),(R Z7833 u108 108),Z704⟩,⟨Z1516,(R Z5301 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z6920,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,Z6981,(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R Z4770 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1650 88),(R Z5473 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2541,Z6139,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u84 84),Z3742,(R Z7166 u108 108),(R Z190 u84 84)⟩,⟨Z980,Z4971,Z980,Z980⟩,⟨(R u104 Z1863 104),(R Z5644 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z6431 u108 108),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R u1 Z421 1),Z4044,(R (R Z7286 u82 82) u108 108),(R u1 Z421 1)⟩,⟨Z1290,(R (R Z5064 u84 84) u102 102),Z1290,Z1290⟩,⟨(R u106 Z2168 106),(R Z5786 u120 120),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3088,(R Z6655 u108 108),Z3088,Z3088⟩⟩,⟨⟨Z588,(R Z4480 u102 102),Z7644,Z588⟩,⟨Z1414,(R Z5224 u84 84),Z1414,Z1414⟩,⟨Z2345,(R Z5964 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z6829 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7001,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z4863,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1736 u42 42),Z5532,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2598 49),(R Z6187 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3793,(R (R Z7197 u82 82) u108 108),Z244⟩,⟨(R Z1074 u86 86),Z4998,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5699 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2926 49),(R Z6476 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z471,Z4104,Z7340,Z471⟩,⟨Z1307,(R Z5124 u120 120),Z1307,Z1307⟩,⟨Z2192,(R Z5809 u102 102),Z2192,Z2192⟩,⟨(R Z3120 u108 108),Z6716,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,Z4582,(R Z7696 u94 94),Z618⟩,⟨(R Z1446 u84 84),(R (R Z5249 u84 84) u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2373 u42 42),Z6007,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3355,(R Z6869 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R Z7043 u82 82),(R u1 Z100 1)⟩,⟨(R u79 Z792 79),(R Z4897 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1797,(R Z5557 u102 102),Z1797,Z1797⟩,⟨Z2654,(R Z6223 u82 82),Z2654,Z2654⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R Z7230 u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),Z5019,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1990,(R (R Z5724 u102 102) u126 126),Z1990,Z1990⟩,⟨(R Z2986 u42 42),(R Z6531 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),Z4172,Z7431,(R u106 Z500 106)⟩,⟨Z1369,Z5149,Z1369,Z1369⟩,⟨Z2248,(R Z5835 u120 120),Z2248,Z2248⟩,⟨Z3196,(R Z6749 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z679,Z4644,(R Z7736 u108 108),Z679⟩,⟨Z1504,(R (R Z5276 u84 84) u126 126),Z1504,Z1504⟩,⟨Z2466,Z6052,Z2466,Z2466⟩,⟨Z3433,(R Z6905 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R Z7107 u94 94),Z159⟩,⟨Z927,(R Z4923 u84 84),Z927,Z927⟩,⟨Z1827,(R Z5586 u126 126),Z1827,Z1827⟩,⟨(R (R Z2699 u84 84) u120 120),Z6279,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,(R Z7251 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1236,Z5045,Z1236,Z1236⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z5760 u102 102) u126 126),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u127 Z3049 127),Z6579,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4368 u126 126),Z7611,(R u79 Z551 79)⟩,⟨Z1398,Z5179,Z1398,Z1398⟩,⟨Z2303,(R Z5868 u126 126),Z2303,Z2303⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z712,Z4716,Z712,Z712⟩,⟨(R u22 Z1520 22),(R (R Z5306 u84 84) u126 126),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2525 113),Z6088,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z6941 u108 108),(R u1 Z4 1)⟩,⟨(R Z721 u94 94),(R Z4734 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5311 u84 84) u120 120) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6107,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z165,Z3725,(R Z7120 u94 94),Z165⟩,⟨Z961,(R Z4931 u84 84),Z961,Z961⟩,⟨Z1838,Z5611,Z1838,Z1838⟩,⟨(R u49 Z2719 49),Z6311,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3976,(R Z7259 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1262,(R Z5050 u126 126),Z1262,Z1262⟩,⟨Z2096,Z5775,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z565,Z4408,Z7627,Z565⟩,⟨Z1403,(R Z5184 u120 120),Z1403,Z1403⟩,⟨Z2326,Z5874,Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z6788 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R (R Z6987 u94 94) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R Z4817 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5506 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z6152 u108 108),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R Z7176 u82 82),(R u1 Z206 1)⟩,⟨(R Z992 u24 24),(R Z4978 u126 126),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6451 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4072,Z7304,(R u65 Z437 65)⟩,⟨Z1296,(R Z5071 u84 84),Z1296,Z1296⟩,⟨(R u106 Z2179 106),(R Z5792 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3095,Z6669,Z3095,Z3095⟩⟩,⟨⟨Z599,Z4508,Z7675,Z599⟩,⟨Z1427,(R (R Z5232 u84 84) u120 120),Z1427,Z1427⟩,⟨Z2352,Z5980,Z2352,Z2352⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z6835 u94 94),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7012,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R (R Z4873 u102 102) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1761 u102 102),(R Z5541 u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),(R Z6199 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3823,(R Z7217 u82 82),(R u22 Z263 22)⟩,⟨(R u22 Z1084 22),(R Z5003 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u54 Z1930 54),(R Z5708 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2943 113),(R Z6496 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4116,(R Z7350 u94 94),(R Z485 u42 42)⟩,⟨Z1318,Z5134,Z1318,Z1318⟩,⟨Z2212,(R (R Z5814 u102 102) u120 120),Z2212,Z2212⟩,⟨(R u63 Z3127 63),Z6723,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4604 u102 102),(R Z7706 u94 94),(R u79 Z646 79)⟩,⟨Z1491,(R (R Z5259 u84 84) u102 102),Z1491,Z1491⟩,⟨(R (R Z2398 u102 102) u126 126),Z6016,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3394,Z6882,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R Z7050 u82 82),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4902 u120 120) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5565 u126 126),Z1809,Z1809⟩,⟨Z2667,Z6244,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z331 79),Z3862,(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨(R u88 Z1165 88),(R Z5025 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2007 104),(R Z5740 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2994 106),Z6540,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4216 u84 84),(R Z7567 u94 94),(R u106 Z505 106)⟩,⟨Z1381,Z5155,Z1381,Z1381⟩,⟨Z2259,(R Z5856 u126 126),Z2259,Z2259⟩,⟨(R u63 Z3238 63),(R Z6755 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4684 u120 120),Z7747,Z691⟩,⟨(R u22 Z1509 22),(R (R (R Z5282 u84 84) u102 102) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u104 Z2494 104),Z6063,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3452,(R Z6911 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3533,(R Z6971 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R Z4748 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6123,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z174,Z3732,(R Z7125 u94 94),Z174⟩,⟨(R Z967 u84 84),(R (R Z4936 u84 84) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R Z5621 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2744 113),Z6404,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4016 u102 102),(R Z7266 u82 82),(R u104 Z394 104)⟩,⟨Z1282,(R Z5054 u120 120),Z1282,Z1282⟩,⟨(R Z2108 u42 42),Z5779,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,Z6608,Z3071,Z3071⟩⟩,⟨⟨Z579,(R Z4436 u102 102),(R Z7634 u94 94),Z579⟩,⟨Z1407,Z5188,Z1407,Z1407⟩,⟨Z2330,(R Z5934 u108 108),Z2330,Z2330⟩,⟨(R u63 Z3266 63),Z6814,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z6992,(R u65 Z32 65)⟩,⟨(R u79 Z750 79),(R Z4825 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5512 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6168,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7183 u82 82) u108 108),(R u65 Z226 65)⟩,⟨Z1063,Z4985,Z1063,Z1063⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨(R u127 Z2850 127),Z6459,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4082,Z7324,(R u65 Z447 65)⟩,⟨Z1300,(R Z5106 u102 102),Z1300,Z1300⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5802 u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3101,(R Z6679 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z608,Z4548,Z7686,Z608⟩,⟨Z1436,(R (R Z5238 u84 84) u102 102),Z1436,Z1436⟩,⟨Z2362,(R Z5988 u94 94),Z2362,Z2362⟩,⟨Z3323,Z6840,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7031,(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4878,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1783,(R Z5548 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6211 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7222 u82 82) u108 108),(R Z294 u86 86)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z5011 u126 126),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R u54 Z1934 54),(R Z5716 u126 126),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2953 113),(R Z6511 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z491,Z4136,(R Z7388 u108 108),Z491⟩,⟨(R (R Z1336 u82 82) u94 94),Z5138,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2235,Z5824,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z6731 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4616 u102 102),(R (R Z7723 u94 94) u108 108),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),(R Z5266 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6032,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3403,Z6891,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R Z7071 u94 94),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5576 u126 126),Z1815,Z1815⟩,⟨Z2681,Z6256,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R (R Z7242 u82 82) u94 94),(R u79 Z341 79)⟩,⟨(R u88 Z1216 88),Z5030,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2029,(R Z5752 u126 126),Z2029,Z2029⟩,⟨(R u106 Z3011 106),(R Z6552 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4332,(R Z7580 u94 94),(R u15 Z519 15)⟩,⟨Z1390,(R Z5161 u102 102),Z1390,Z1390⟩,⟨(R Z2263 u42 42),(R Z5860 u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3247 63),(R Z6761 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4696,(R Z7788 u108 108),Z695⟩,⟨Z1513,(R Z5288 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2510 49),Z6071,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z6916 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z6977 u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4757,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R Z5445 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z185,Z3738,Z7148,Z185⟩,⟨Z974,Z4968,Z974,Z974⟩,⟨Z1854,(R Z5629 u120 120),Z1854,Z1854⟩,⟨(R u54 (R u22 Z2757 22) 54),Z6416,(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨Z406,Z4033,(R Z7280 u82 82),Z406⟩,⟨Z1287,(R Z5061 u84 84),Z1287,Z1287⟩,⟨(R u106 Z2115 106),(R Z5783 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3085,Z6616,Z3085,Z3085⟩⟩,⟨⟨Z585,Z4464,(R Z7639 u94 94),Z585⟩,⟨Z1411,(R Z5192 u126 126),Z1411,Z1411⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨(R u63 Z3270 63),(R Z6824 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z6997,(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R Z4850 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1733 u42 42),(R Z5520 u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),(R Z6183 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7190 u82 82),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R Z4990 u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1912,(R (R Z5679 u102 102) u126 126),Z1912,Z1912⟩,⟨Z2912,Z6472,Z2912,Z2912⟩⟩,⟨⟨Z455,Z4092,Z7337,Z455⟩,⟨Z1304,Z5111,Z1304,Z1304⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5806 u102 102) u126 126),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3112,Z6713,Z3112,Z3112⟩⟩,⟨⟨(R Z615 u108 108),Z4572,(R (R Z7692 u94 94) u108 108),(R Z615 u108 108)⟩,⟨Z1443,(R Z5245 u84 84),Z1443,Z1443⟩,⟨(R Z2369 u42 42),Z5996,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3328,Z6847,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7040 u82 82),Z88⟩,⟨(R u79 Z789 79),Z4892,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1789,(R Z5554 u102 102),Z1789,Z1789⟩,⟨Z2645,(R Z6219 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3843,(R (R Z7227 u82 82) u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R u54 Z1944 54),(R Z5721 u102 102),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2965,(R Z6520 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z497,(R Z4156 u102 102),(R Z7423 u94 94),Z497⟩,⟨Z1343,(R Z5145 u120 120),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z5828,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3175 u126 126),Z6745,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z669,Z4632,(R Z7729 u94 94),Z669⟩,⟨Z1501,(R Z5273 u84 84),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R Z6901 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z149,Z3697,(R Z7102 u108 108),Z149⟩,⟨Z922,Z4919,Z922,Z922⟩,⟨Z1821,(R Z5583 u126 126),Z1821,Z1821⟩,⟨(R (R Z2696 u84 84) u120 120),Z6272,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z349,Z3878,(R (R Z7247 u82 82) u94 94),Z349⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z5042,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u104 Z2074 104),(R Z5757 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3025 63),Z6568,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4352,(R Z7587 u94 94),(R u79 Z544 79)⟩,⟨Z1395,Z5167,Z1395,Z1395⟩,⟨(R Z2268 u42 42),Z5864,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3251 127),(R Z6768 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R Z4712 u120 120),(R Z7843 u108 108),Z706⟩,⟨(R u22 Z1517 22),(R (R Z5302 u84 84) u126 126),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2518 49),(R Z6083 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R Z6921 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z6982 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R Z4771 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1652 88),(R Z5477 u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6140,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩⟩,⟨⟨(R Z191 u84 84),Z3745,Z7167,(R Z191 u84 84)⟩,⟨Z984,Z4973,Z984,Z984⟩,⟨(R Z1868 u108 108),Z5645,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z6432 u108 108),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4048 u126 126),(R Z7287 u82 82),(R u1 Z424 1)⟩,⟨Z1292,(R Z5067 u84 84),Z1292,Z1292⟩,⟨(R u106 Z2169 106),(R (R Z5787 u120 120) u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3091,(R Z6656 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z590,Z4492,Z7648,Z590⟩,⟨Z1421,(R Z5225 u84 84),Z1421,Z1421⟩,⟨Z2347,Z5967,Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z6830 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7004 u108 108),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),Z4864,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1737 u42 42),(R Z5533 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2606 49),(R Z6188 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z247,Z3794,(R Z7198 u82 82),Z247⟩,⟨Z1075,(R Z4999 u120 120),Z1075,Z1075⟩,⟨(R Z1920 u102 102),Z5700,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2929 49),Z6480,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z481 u42 42),Z4106,Z7342,(R Z481 u42 42)⟩,⟨Z1308,(R Z5126 u126 126),Z1308,Z1308⟩,⟨Z2193,(R (R Z5810 u102 102) u126 126),Z2193,Z2193⟩,⟨(R Z3121 u108 108),Z6719,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4584,(R Z7697 u94 94),(R u15 Z621 15)⟩,⟨Z1447,(R Z5254 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2375 106),Z6008,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3357,(R Z6874 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7044 u82 82),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),(R Z4898 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1798,(R (R Z5558 u102 102) u126 126),Z1798,Z1798⟩,⟨Z2660,(R Z6224 u82 82),Z2660,Z2660⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7232 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1158 88),(R Z5020 u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2001 u40 40),Z5726,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2988 u42 42),(R Z6532 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z4176,(R Z7434 u94 94),(R u106 Z501 106)⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨Z2249,(R (R Z5836 u120 120) u126 126),Z2249,Z2249⟩,⟨(R u54 Z3197 54),(R Z6751 u82 82),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z686,(R Z4648 u126 126),Z7738,Z686⟩,⟨(R u22 Z1505 22),(R (R Z5277 u84 84) u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2467,Z6055,Z2467,Z2467⟩,⟨Z3434,(R (R Z6906 u82 82) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3704,Z7115,Z160⟩,⟨Z938,(R Z4924 u84 84),Z938,Z938⟩,⟨Z1828,Z5594,Z1828,Z1828⟩,⟨Z2700,Z6280,Z2700,Z2700⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,(R (R Z7252 u82 82) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1238,(R Z5046 u126 126),Z1238,Z1238⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5762,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u127 Z3050 127),Z6580,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4376,(R Z7618 u108 108),(R u79 Z555 79)⟩,⟨Z1399,(R Z5180 u120 120),Z1399,Z1399⟩,⟨Z2304,(R Z5869 u120 120),Z2304,Z2304⟩,⟨(R u127 Z3255 127),Z6778,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,(R Z4720 u126 126),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u84 84) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6091,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R Z6935 u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3508,Z6942,(R u1 Z5 1)⟩,⟨(R Z722 u94 94),Z4737,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5312 u84 84) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6108,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z166,Z3726,(R Z7122 u94 94),Z166⟩,⟨(R Z964 u84 84),(R Z4933 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1843 u40 40),Z5613,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2738 113),Z6312,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3980,(R (R Z7260 u82 82) u108 108),(R u88 Z391 88)⟩,⟨Z1264,(R Z5051 u120 120),Z1264,Z1264⟩,⟨(R Z2104 u42 42),(R Z5776 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),Z6591,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z569,(R Z4420 u126 126),Z7629,Z569⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2327,(R Z5886 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3261 127),Z6790,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R Z6988 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),Z4820,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5507 u120 120) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6155,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R Z7177 u82 82) u94 94),(R u1 Z213 1)⟩,⟨(R Z996 u24 24),Z4980,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1886,(R Z5654 u102 102),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z6452 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4076,Z7320,(R u65 Z440 65)⟩,⟨Z1297,(R (R Z5072 u84 84) u126 126),Z1297,Z1297⟩,⟨(R u106 Z2180 106),(R (R Z5793 u102 102) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3096,Z6672,Z3096,Z3096⟩⟩,⟨⟨Z602,(R Z4512 u126 126),(R Z7679 u108 108),Z602⟩,⟨Z1430,(R (R Z5234 u84 84) u126 126),Z1430,Z1430⟩,⟨Z2356,Z5983,Z2356,Z2356⟩,⟨Z3317,(R Z6836 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7015,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4874 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R Z5542 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6200 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3826,(R Z7218 u82 82),(R u22 Z267 22)⟩,⟨(R u54 (R u22 Z1085 22) 54),Z5008,(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R Z6499 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z486,(R Z4120 u126 126),(R Z7352 u94 94),Z486⟩,⟨Z1324,(R Z5135 u120 120),Z1324,Z1324⟩,⟨Z2214,(R (R (R Z5815 u102 102) u120 120) u126 126),Z2214,Z2214⟩,⟨(R u63 Z3128 63),Z6725,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4608 u102 102),(R Z7708 u94 94),(R u79 Z647 79)⟩,⟨Z1492,(R Z5262 u84 84),Z1492,Z1492⟩,⟨Z2401,Z6019,Z2401,Z2401⟩,⟨Z3395,(R Z6884 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R Z7052 u82 82),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,Z5572,Z1812,Z1812⟩,⟨Z2668,Z6248,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R (R Z7238 u82 82) u94 94),(R u79 Z334 79)⟩,⟨Z1168,(R (R Z5026 u102 102) u120 120),Z1168,Z1168⟩,⟨(R u104 Z2009 104),(R Z5749 u126 126),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z3001 106),Z6547,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z506,(R (R Z4220 u84 84) u102 102),(R Z7573 u108 108),Z506⟩,⟨Z1383,(R Z5156 u126 126),Z1383,Z1383⟩,⟨Z2260,(R Z5857 u120 120),Z2260,Z2260⟩,⟨(R u63 Z3241 63),(R Z6756 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,Z4686,(R Z7759 u108 108),Z692⟩,⟨Z1510,(R (R Z5283 u84 84) u102 102),Z1510,Z1510⟩,⟨(R u104 Z2495 104),Z6064,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3455,(R (R Z6912 u82 82) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3536,Z6972,(R u1 Z10 1)⟩,⟨(R u15 Z730 15),Z4749,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z5437,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),Z6124,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z176,Z3733,(R Z7127 u94 94),Z176⟩,⟨Z969,(R Z4957 u102 102),Z969,Z969⟩,⟨Z1848,(R (R Z5622 u102 102) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2745 113),(R Z6408 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4025,(R (R Z7267 u82 82) u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1283,(R (R Z5055 u120 120) u126 126),Z1283,Z1283⟩,⟨(R u106 Z2110 106),(R Z5780 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3079,(R Z6611 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z580,Z4448,(R Z7635 u94 94),Z580⟩,⟨Z1408,(R Z5189 u126 126),Z1408,Z1408⟩,⟨Z2338,Z5950,Z2338,Z2338⟩,⟨(R u63 Z3267 63),Z6817,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z6993,(R u65 Z34 65)⟩,⟨(R u79 Z751 79),Z4832,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5515,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6172 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7184 u82 82),(R u65 Z227 65)⟩,⟨Z1064,Z4987,Z1064,Z1064⟩,⟨Z1896,(R Z5662 u126 126),Z1896,Z1896⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4084,(R Z7332 u94 94),(R u65 Z449 65)⟩,⟨Z1301,Z5107,Z1301,Z1301⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5803 u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3106,(R Z6688 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z612,(R Z4552 u126 126),(R Z7688 u94 94),Z612⟩,⟨Z1439,(R Z5241 u84 84),Z1439,Z1439⟩,⟨Z2363,Z5991,Z2363,Z2363⟩,⟨Z3324,(R Z6843 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7035,(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4889,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,(R Z5550 u126 126),Z1786,Z1786⟩,⟨(R u113 Z2634 113),(R Z6212 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R Z7223 u82 82),(R Z295 u102 102)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z5012 u102 102),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R u54 Z1941 54),(R Z5717 u102 102),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2955 113),(R Z6512 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4140,(R Z7389 u108 108),(R u106 Z492 106)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5139 u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2236 u108 108),(R Z5825 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4618 u102 102) u126 126),(R (R Z7724 u94 94) u108 108),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),(R (R Z5267 u84 84) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7096 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z875 22),Z4915,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1817,Z5577,Z1817,Z1817⟩,⟨Z2687,Z6260,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z5031,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u104 Z2061 104),(R Z5753 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3013 u126 126),Z6555,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4336 u102 102),(R (R Z7583 u94 94) u108 108),(R u15 Z531 15)⟩,⟨Z1392,(R (R Z5162 u102 102) u120 120),Z1392,Z1392⟩,⟨(R Z2264 u42 42),(R (R Z5861 u120 120) u126 126),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3248 127),(R Z6763 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R Z4700 u120 120),Z7791,Z697⟩,⟨(R u22 Z1514 22),(R Z5299 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2511 49),Z6072,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z6917,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,Z6978,(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R Z4759 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),Z5467,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2539 113),Z6135,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3739,(R Z7163 u108 108),(R Z188 u84 84)⟩,⟨Z978,Z4969,Z978,Z978⟩,⟨(R u104 Z1856 104),(R Z5640 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u54 Z2767 54),Z6420,(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u1 Z414 1),Z4035,(R (R Z7283 u82 82) u108 108),(R u1 Z414 1)⟩,⟨Z1288,(R Z5062 u84 84),Z1288,Z1288⟩,⟨Z2135,Z5784,Z2135,Z2135⟩,⟨Z3086,Z6619,Z3086,Z3086⟩⟩,⟨⟨Z586,(R Z4468 u126 126),(R Z7640 u94 94),Z586⟩,⟨Z1412,(R Z5208 u84 84),Z1412,Z1412⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z6998,(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R Z4859 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1734 u42 42),Z5521,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2594,(R Z6184 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R (R Z7191 u82 82) u94 94),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),Z4991,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1917,Z5694,Z1917,Z1917⟩,⟨(R u49 Z2920 49),(R Z6474 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4098,(R Z7338 u108 108),Z459⟩,⟨Z1305,(R Z5112 u120 120),Z1305,Z1305⟩,⟨Z2189,(R Z5807 u102 102),Z2189,Z2189⟩,⟨Z3115,(R Z6714 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z616 u108 108),Z4574,(R Z7693 u94 94),(R Z616 u108 108)⟩,⟨(R Z1444 u84 84),(R (R Z5246 u84 84) u126 126),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2370 u42 42),Z5999,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3351,(R Z6851 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7041 u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),(R Z4893 u126 126),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1791,(R Z5555 u102 102),Z1791,Z1791⟩,⟨Z2647,(R Z6220 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3847,(R Z7228 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z5017,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,(R (R Z5722 u102 102) u120 120),Z1977,Z1977⟩,⟨Z2966,(R Z6523 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u106 Z498 106),Z4160,Z7424,(R u106 Z498 106)⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨Z2241,(R Z5832 u120 120),Z2241,Z2241⟩,⟨(R u54 Z3194 54),Z6747,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z671,Z4636,(R Z7731 u94 94),Z671⟩,⟨(R u22 Z1502 22),(R (R Z5274 u84 84) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6043,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R Z6902 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z155,Z3699,Z7104,Z155⟩,⟨Z924,(R Z4920 u126 126),Z924,Z924⟩,⟨Z1822,(R Z5584 u120 120),Z1822,Z1822⟩,⟨(R Z2697 u84 84),(R Z6275 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z353,Z3879,(R Z7248 u82 82),Z353⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z5043,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5758 u102 102) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u63 Z3037 63),Z6571,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4356,Z7591,(R u79 Z545 79)⟩,⟨Z1396,Z5170,Z1396,Z1396⟩,⟨Z2295,(R Z5865 u126 126),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6774 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,Z4713,(R Z7845 u108 108),Z708⟩,⟨(R u22 Z1518 22),(R Z5303 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2520 49),(R Z6084 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3488,Z6922,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z6983 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R (R Z4775 u84 84) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1655 u94 94),(R (R Z5478 u102 102) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2543 49),Z6147,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3746,Z7171,(R Z192 u84 84)⟩,⟨Z985,Z4974,Z985,Z985⟩,⟨Z1871,(R Z5647 u120 120),Z1871,Z1871⟩,⟨(R u54 Z2774 54),Z6436,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4052,(R Z7289 u82 82),(R u1 Z426 1)⟩,⟨Z1293,(R Z5068 u84 84),Z1293,Z1293⟩,⟨(R u106 Z2170 106),(R Z5788 u126 126),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3092,Z6659,Z3092,Z3092⟩⟩,⟨⟨Z591,Z4496,Z7649,Z591⟩,⟨Z1423,(R (R Z5226 u84 84) u102 102),Z1423,Z1423⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨(R u127 Z3296 127),(R Z6831 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7006,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4870 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1752 106),Z5536,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2608 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z249,Z3797,(R Z7199 u82 82),Z249⟩,⟨(R u22 Z1081 22),Z5000,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1922 u102 102),Z5703,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6483,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z482 u42 42),Z4108,(R Z7344 u94 94),(R Z482 u42 42)⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2197,(R (R Z5811 u102 102) u120 120),Z2197,Z2197⟩,⟨(R Z3122 u108 108),(R Z6720 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4588 u126 126),(R (R Z7700 u94 94) u108 108),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5255 u84 84) u120 120),Z1470,Z1470⟩,⟨Z2378,(R Z6011 u108 108),Z2378,Z2378⟩,⟨Z3359,(R Z6875 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7045 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z794 79),Z4899,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1799,Z5560,Z1799,Z1799⟩,⟨Z2664,(R Z6231 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z318 15),Z3858,(R (R Z7233 u82 82) u108 108),(R u15 Z318 15)⟩,⟨(R u88 Z1159 88),(R Z5021 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2002 u40 40),Z5728,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2989 u42 42),Z6535,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z502,(R Z4180 u120 120),(R (R Z7439 u94 94) u108 108),Z502⟩,⟨Z1371,Z5152,Z1371,Z1371⟩,⟨Z2250,Z5853,Z2250,Z2250⟩,⟨Z3200,(R Z6752 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z688,Z4676,Z7742,Z688⟩,⟨Z1506,(R (R Z5279 u84 84) u102 102),Z1506,Z1506⟩,⟨Z2477,Z6056,Z2477,Z2477⟩,⟨Z3436,(R Z6907 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3706,Z7117,Z161⟩,⟨Z940,(R Z4926 u84 84),Z940,Z940⟩,⟨Z1832,(R Z5595 u120 120),Z1832,Z1832⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6283,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,(R Z7254 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1239,Z5047,Z1239,Z1239⟩,⟨(R (R u104 Z2081 104) u120 120),Z5763,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u127 Z3051 127),(R Z6583 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4384,Z7622,(R u79 Z556 79)⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨Z2317,(R (R Z5870 u120 120) u126 126),Z2317,Z2317⟩,⟨(R u127 Z3257 127),Z6781,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4724 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z6960 u94 94),(R u1 Z6 1)⟩,⟨(R Z723 u94 94),(R Z4742 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5421,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6119,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z167,Z3729,(R (R Z7123 u94 94) u108 108),Z167⟩,⟨(R Z965 u84 84),(R (R Z4934 u84 84) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1844 u40 40),(R Z5619 u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2739 113),Z6327,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3992,(R Z7262 u82 82),(R u104 Z392 104)⟩,⟨Z1267,Z5052,Z1267,Z1267⟩,⟨(R Z2105 u42 42),Z5777,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z574,Z4428,Z7631,Z574⟩,⟨Z1405,(R Z5186 u126 126),Z1405,Z1405⟩,⟨Z2328,Z5914,Z2328,Z2328⟩,⟨(R u127 Z3263 127),(R Z6807 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z6989 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4822,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6156,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7178 u82 82),(R u65 Z221 65)⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨Z1892,Z5659,Z1892,Z1892⟩,⟨(R u127 Z2847 127),Z6455,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R Z7321 u94 94),(R u65 Z441 65)⟩,⟨Z1298,Z5103,Z1298,Z1298⟩,⟨(R u106 Z2181 106),(R Z5794 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3097,(R Z6675 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z603,(R Z4520 u102 102),(R Z7681 u108 108),Z603⟩,⟨Z1432,(R Z5236 u84 84),Z1432,Z1432⟩,⟨Z2357,Z5984,Z2357,Z2357⟩,⟨Z3318,(R Z6838 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7024,(R u65 Z63 65)⟩,⟨(R u15 Z767 15),(R (R Z4875 u102 102) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,Z5545,Z1770,Z1770⟩,⟨(R u113 Z2624 113),(R Z6203 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3828,(R Z7219 u82 82),Z275⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z5009 u120 120),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨(R u54 Z1932 54),Z5713,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2947 113),(R Z6500 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z488,(R Z4124 u84 84),Z7354,Z488⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨Z2230,(R (R Z5816 u102 102) u126 126),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z6726 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4612 u102 102) u120 120),(R Z7709 u94 94),(R u79 Z648 79)⟩,⟨Z1493,(R Z5264 u84 84),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6028,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z6889,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,Z7056,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4907,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨Z2670,(R Z6252 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R (R Z7239 u82 82) u94 94),(R u79 Z335 79)⟩,⟨Z1171,(R Z5027 u102 102),Z1171,Z1171⟩,⟨(R u104 Z2010 104),(R Z5750 u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 Z3005 106),Z6548,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z512,(R Z4232 u84 84),Z7577,Z512⟩,⟨Z1388,(R Z5159 u102 102),Z1388,Z1388⟩,⟨Z2261,Z5858,Z2261,Z2261⟩,⟨(R u63 Z3244 63),(R (R Z6759 u82 82) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,Z4688,(R Z7760 u108 108),Z693⟩,⟨(R u22 Z1511 22),(R (R (R Z5284 u84 84) u102 102) u126 126),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2503 u108 108),Z6067,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z6913 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z6974,(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R Z4750 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),Z5439,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2536 113),(R Z6128 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z178,Z3735,Z7129,Z178⟩,⟨Z972,(R Z4963 u120 120),Z972,Z972⟩,⟨(R u104 Z1850 104),(R Z5623 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2750 u118 118),Z6411,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4027,(R Z7269 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1285,(R Z5056 u126 126),Z1285,Z1285⟩,⟨(R u106 Z2112 106),Z5781,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3082,(R Z6612 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z581,Z4456,(R Z7637 u94 94),Z581⟩,⟨Z1409,(R Z5190 u120 120),Z1409,Z1409⟩,⟨Z2339,Z5955,Z2339,Z2339⟩,⟨(R u63 Z3268 63),(R Z6818 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z6995,Z35⟩,⟨(R u79 Z752 79),Z4834,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5517,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6175 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7185 u82 82),(R u65 Z232 65)⟩,⟨Z1065,(R Z4988 u120 120),Z1065,Z1065⟩,⟨Z1897,(R Z5676 u102 102),Z1897,Z1897⟩,⟨(R Z2855 u120 120),Z6463,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4086 u102 102),Z7333,(R u65 Z450 65)⟩,⟨Z1302,Z5109,Z1302,Z1302⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5804 u102 102) u120 120),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3108,Z6691,Z3108,Z3108⟩⟩,⟨⟨(R Z613 u108 108),(R Z4556 u102 102),(R Z7689 u94 94),(R Z613 u108 108)⟩,⟨(R Z1441 u84 84),(R Z5243 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2364,Z5992,Z2364,Z2364⟩,⟨Z3326,Z6844,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7037 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4890,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R Z5551 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2635 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R Z7224 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1096 22) 54),Z5013,(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z1942,(R Z5719 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4144,Z7392,(R u106 Z495 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5142,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2237 u108 108),Z5826,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6737 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4620 u102 102) u126 126),(R (R Z7726 u94 94) u108 108),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),(R (R Z5268 u84 84) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3413,(R Z6896 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3686,Z7098,Z139⟩,⟨Z888,Z4916,Z888,Z888⟩,⟨Z1818,(R Z5580 u126 126),Z1818,Z1818⟩,⟨(R Z2694 u120 120),Z6264,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7244 u82 82) u94 94),(R u79 Z344 79)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z5032,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u104 Z2063 104),(R Z5755 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z4340,(R Z7584 u94 94),(R u79 Z539 79)⟩,⟨Z1393,(R Z5163 u102 102),Z1393,Z1393⟩,⟨(R Z2265 u42 42),(R Z5862 u126 126),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3249 127),Z6764,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4704,(R Z7808 u108 108),Z702⟩,⟨(R u22 Z1515 22),(R (R Z5300 u84 84) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2514 49),Z6079,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3464,Z6919,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z6979,(R u65 Z20 65)⟩,⟨(R u15 Z739 15),Z4766,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1649 88),Z5469,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2540 113),Z6136,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z189,Z3741,(R Z7164 u108 108),Z189⟩,⟨Z979,(R Z4970 u102 102),Z979,Z979⟩,⟨(R u104 Z1857 104),Z5643,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6428,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4040 u120 120),(R (R Z7284 u82 82) u108 108),(R u1 Z415 1)⟩,⟨Z1289,(R Z5063 u84 84),Z1289,Z1289⟩,⟨(R u106 Z2167 106),(R Z5785 u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨Z587,Z4476,(R Z7642 u94 94),Z587⟩,⟨Z1413,(R Z5222 u84 84),Z1413,Z1413⟩,⟨Z2344,(R Z5963 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3272 63),Z6828,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7000,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),Z4862,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1735,(R Z5531 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2597 49),(R Z6185 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7192 u82 82),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z4996,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1918 u102 102),Z5696,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6475 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,Z4100,Z7339,Z460⟩,⟨Z1306,(R Z5114 u126 126),Z1306,Z1306⟩,⟨Z2191,(R (R Z5808 u102 102) u120 120),Z2191,Z2191⟩,⟨(R Z3118 u108 108),Z6715,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),Z4576,(R Z7694 u94 94),(R Z617 u108 108)⟩,⟨(R Z1445 u84 84),(R Z5247 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2371 u42 42),Z6000,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3352,Z6853,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R Z7042 u82 82) u94 94),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),Z4894,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1796,(R (R Z5556 u102 102) u120 120),Z1796,Z1796⟩,⟨Z2652,(R Z6222 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7229 u82 82),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R Z5018 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1989,(R Z5723 u102 102),Z1989,Z1989⟩,⟨Z2978,(R Z6524 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z499,Z4168,Z7430,Z499⟩,⟨Z1366,(R Z5147 u126 126),Z1366,Z1366⟩,⟨Z2247,Z5833,Z2247,Z2247⟩,⟨(R u54 Z3195 54),(R Z6748 u82 82),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z677,(R Z4640 u120 120),Z7733,Z677⟩,⟨Z1503,(R Z5275 u84 84),Z1503,Z1503⟩,⟨Z2454,Z6051,Z2454,Z2454⟩,⟨Z3432,(R Z6904 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7106,Z158⟩,⟨Z926,(R Z4922 u84 84),Z926,Z926⟩,⟨Z1826,(R (R Z5585 u120 120) u126 126),Z1826,Z1826⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6276 u108 108),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R Z374 u24 24),Z3880,(R Z7249 u82 82),(R Z374 u24 24)⟩,⟨Z1235,(R Z5044 u120 120),Z1235,Z1235⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5759 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z6572,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4364,Z7604,(R u79 Z550 79)⟩,⟨Z1397,Z5178,Z1397,Z1397⟩,⟨Z2300,(R (R Z5867 u120 120) u126 126),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6775,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4714,Z7850,Z710⟩,⟨Z1519,(R (R Z5304 u84 84) u120 120),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6087,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z6929,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z6984 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R (R Z4781 u84 84) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5479 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6148,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3747,(R Z7173 u82 82),(R Z193 u84 84)⟩,⟨Z986,Z4975,Z986,Z986⟩,⟨Z1873,(R Z5650 u120 120),Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6439,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z429,Z4064,(R Z7291 u82 82),Z429⟩,⟨Z1294,(R Z5069 u84 84),Z1294,Z1294⟩,⟨(R u106 Z2171 106),(R Z5790 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,Z6660,Z3093,Z3093⟩⟩,⟨⟨Z593,Z4500,Z7657,Z593⟩,⟨Z1424,(R Z5229 u84 84),Z1424,Z1424⟩,⟨Z2350,Z5971,Z2350,Z2350⟩,⟨(R u127 Z3297 127),(R Z6833 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7010,(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R Z4871 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z1753 106),Z5538,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),(R Z6195 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3799,(R Z7215 u82 82),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),(R Z5001 u126 126),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1923,(R Z5704 u126 126),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6492,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4112 u120 120),(R (R Z7348 u94 94) u108 108),(R Z483 u42 42)⟩,⟨Z1314,Z5128,Z1314,Z1314⟩,⟨Z2198,(R Z5812 u102 102),Z2198,Z2198⟩,⟨(R Z3123 u108 108),Z6721,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4592 u102 102),(R Z7701 u94 94),(R u15 Z634 15)⟩,⟨Z1471,(R (R Z5257 u84 84) u126 126),Z1471,Z1471⟩,⟨(R u106 Z2381 106),(R Z6012 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3392,(R Z6877 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7047 u82 82),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4900 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,Z5562,Z1800,Z1800⟩,⟨Z2665,(R Z6232 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z7234 u82 82),(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),(R Z5023 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2004 104),Z5738,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2990 u42 42),Z6536,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z4184,(R Z7440 u94 94),(R u106 Z503 106)⟩,⟨Z1375,Z5153,Z1375,Z1375⟩,⟨Z2251,(R Z5854 u120 120),Z2251,Z2251⟩,⟨(R u63 Z3233 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4678,(R Z7743 u108 108),Z689⟩,⟨Z1507,(R (R Z5280 u84 84) u102 102),Z1507,Z1507⟩,⟨(R Z2478 u40 40),(R Z6059 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3437,(R Z6908 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3716,(R Z7118 u94 94),Z163⟩,⟨Z941,(R Z4927 u84 84),Z941,Z941⟩,⟨Z1833,(R Z5599 u102 102),Z1833,Z1833⟩,⟨(R u49 Z2712 49),Z6292,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3885,(R Z7256 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1259,(R Z5048 u120 120),Z1259,Z1259⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5766,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6584 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4388 u102 102),(R Z7623 u108 108),(R u79 Z557 79)⟩,⟨Z1401,(R Z5182 u126 126),Z1401,Z1401⟩,⟨Z2318,(R Z5871 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z6782 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R (R Z4728 u120 120) u126 126),Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5309 u84 84) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6103 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33330 ok33330)
