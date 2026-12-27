import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 1008923970718318644) (lf 12282290311) (lf 12282290311)) (node (lf 794641) (lf 828755793682972680) (lf 794641) (lf 794641)) (lf 1153058410315284664)) (node (node (lf 79174300680324) (lf 16644595832) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864371) (lf 105014500835336) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 9002812825677532119052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 14429659287) (lf 819738698689445912) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 1098983323579875366) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 7231970447087142141994) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 95661001654316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 122608700686404) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 8707755023276515573828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619))) (node (node (node (lf 1597587) (lf 138549404860460) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 138550948364346) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 882806686598234120) (lf 14161584277) (lf 14161584277)) (lf 16846315707)) (node (node (lf 13892706443) (lf 1135039058432458864) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 122610311200776) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 1062926485121859596) (lf 16980353181) (lf 16980353181)) (lf 8657969249)) (node (node (lf 84628054252200188107210760) (lf 9150449835259330035736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504365) (lf 846774592856358962) (lf 33539064504365) (lf 33539064504365)) (node (lf 15503777959) (lf 8117396152626348228658) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 1826977) (lf 1116992771199516716) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 122609103339594) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577880275) (lf 3506559))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 117661569302606) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 990899676335603720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139105067180253)) (node (node (lf 10134659219) (lf 927820693310439440) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 105012756414476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668572) (lf 8707664924895688933396) (lf 140752589668572) (lf 140752589668572)) (lf 3285391)) (node (node (lf 10537361547) (lf 9150666008041444212760) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 882810542673657912) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846250155) (lf 8117414170323392626744) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 2214797329) (lf 1135026961187029036) (lf 2214797329) (lf 2214797329)) (node (lf 5973254153) (lf 129757338239064) (lf 5973254153) (lf 5973254153)) (lf 16980549875) (lf 1134996725959720976))) (node (node (node (lf 13624254603) (lf 927847087293972544) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 136354475212896) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 1099008059235991560) (lf 66526963769369) (lf 66526963769369)) (lf 9335178535360133824700)) (node (node (lf 10268876947) (lf 9150548910053085855760) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 122605479329812) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 1098959680724336660) (lf 1876131) (lf 1876131)) (lf 3490073)) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 990896933999181884) (lf 1564859) (lf 1564859)) (node (lf 138554573168868) (lf 9003074058645175894072) (lf 138554573168868) (lf 138554573168868)) (lf 3490145)) (node (node (lf 8265006124671490523280) (lf 864793387331960884) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5302214727) (lf 891789696731021320) (lf 5302214727) (lf 5302214727)) (lf 16577781943) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 100060054863916) (lf 1138821) (lf 1138821)) (node (lf 1507494) (lf 8855301946572114755638) (lf 1507494) (lf 1507494)) (node (lf 50033618214931) (lf 93464394285064) (lf 50033618214931) (lf 50033618214931)) (lf 140754200461496)) (node (node (lf 1171471) (lf 1080977171206242382) (lf 1171471) (lf 1171471)) (node (lf 3557187605) (lf 105015708942344) (lf 3557187605) (lf 3557187605)) (node (lf 53332555816989) (lf 9002839847275296391180) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 14429642887) (lf 1008889885857579032) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1004410480452206634) (lf 102816351084699) (lf 102816351084699)) (node (lf 827461) (lf 9002857878166480322602) (lf 827461) (lf 827461)) (lf 3359023)) (node (node (lf 270359) (lf 100059182432300) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1099000917779185732) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242088) (lf 1062957271447568452) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506553))) (node (node (node (lf 73733) (lf 100066497314868) (lf 73733) (lf 73733)) (node (lf 59926403964941) (lf 119859653066816) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443482261) (lf 101160975794184) (lf 16443482261) (lf 16443482261)) (lf 2072701)) (node (node (lf 7600842263877932630150) (lf 702640710196887568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 129755190755336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 9003074034455920082956) (lf 778331) (lf 778331)) (lf 17249050865)) (node (node (lf 828750302635278484) (lf 119856968712216) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860077) (lf 1004411580500721714) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 846774592386596914) (lf 1925227) (lf 1925227)) (lf 3473723)) (node (node (lf 1826971) (lf 1135012667535654956) (lf 1826971) (lf 1826971)) (node (lf 581701) (lf 122609640079442) (lf 581701) (lf 581701)) (lf 16309182643) (lf 734172510832263184))) (node (node (node (lf 13355901063) (lf 1116999922186387510) (lf 13355901063) (lf 13355901063)) (node (lf 1581231) (lf 136353267253326) (lf 1581231) (lf 1581231)) (node (lf 999917328870719638) (lf 108858631045128) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224719037)) (node (node (lf 12013723795) (lf 7600923328666862616592) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1062972117002059788) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589668512) (lf 828743702276407316) (lf 140752589668512) (lf 140752589668512)) (lf 3178765)) (node (node (lf 14698111115) (lf 864776894657429532) (lf 14698111115) (lf 14698111115)) (node (lf 105565801365660) (lf 105015709335608) (lf 105565801365660) (lf 105565801365660)) (node (lf 68727060930605) (lf 7305793459875714990136) (lf 68727060930605) (lf 68727060930605)) (lf 3162443)) (node (node (lf 6509830161) (lf 113261375242286) (lf 6509830161) (lf 6509830161)) (node (lf 860169) (lf 122610311299164) (lf 860169) (lf 860169)) (lf 1135043461982863588) (lf 878297595049787416))) (node (node (node (lf 13624369291) (lf 1008911876090257472) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578937106450) (lf 138555109113976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 67626206978123) (lf 666609716570521612) (lf 67626206978123) (lf 67626206978123)) (lf 1056879)) (node (node (lf 10537312389) (lf 7895909108658213191704) (lf 10537312389) (lf 10537312389)) (node (lf 12953526425) (lf 1062972117538930708) (lf 12953526425) (lf 12953526425)) (node (lf 1892515) (lf 6936804525309719674918) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 121508719730843) (lf 9298023790048298139676) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806208975238779568160) (lf 1062972120223285308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960495) (lf 891816087292264508) (lf 7449960495) (lf 7449960495)) (lf 3309923)) (node (node (lf 160532187676676) (lf 1008911876090232884) (lf 160532187676676) (lf 160532187676676)) (node (lf 1071978770998051014) (lf 1062926485121237000) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 66528306077785) (lf 89620667007004)))) (node (node (node (node (lf 1138823) (lf 1335340) (lf 1138823) (lf 1138823)) (node (lf 10994520702001000833034) (lf 131953610063926) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698602707) (lf 1098971775351734280) (lf 14698602707) (lf 14698602707)) (lf 8255332411)) (node (node (lf 5301723147) (lf 1008926174237950042) (lf 5301723147) (lf 5301723147)) (node (lf 3825639445) (lf 122608834625544) (lf 3825639445) (lf 3825639445)) (node (lf 15101305051) (lf 9002857861673805905932) (lf 15101305051) (lf 15101305051)) (lf 9445859000902036996286)) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 105014769680426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 891806191687614506) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 778267) (lf 113254932578348) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 1004423676470984774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990771) (lf 134148204068952) (lf 1990771) (lf 1990771)) (lf 3375485))) (node (node (node (lf 172037) (lf 119857706909748) (lf 172037) (lf 172037)) (node (lf 11068532865973856059404) (lf 138551351017536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134155184259220) (lf 1098979471933243400) (lf 134155184259220) (lf 134155184259220)) (lf 68726792364093)) (node (node (lf 10035172900632860393480) (lf 9297861653864642740240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 1004384090159480844) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 765693306419363860) (lf 1827035) (lf 1827035)) (lf 17249018081)) (node (node (lf 101165808427158) (lf 138548666662936) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311925) (lf 105015306551346) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 7305793456577180106802) (lf 7181262891) (lf 7181262891)) (lf 3375425)) (node (node (lf 1564815) (lf 15033172012) (lf 1564815) (lf 1564815)) (node (lf 581641) (lf 1062972121699680338) (lf 581641) (lf 581641)) (lf 68727597867061) (lf 837759150552727568))) (node (node (node (lf 1138699) (lf 1008908582051905594) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 131955757547606) (lf 16174817455) (lf 16174817455)) (node (lf 6510288983) (lf 120952453791752) (lf 6510288983) (lf 6510288983)) (lf 139104664527069)) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 1004400583371014164) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 8117414150532183326740) (lf 876647) (lf 876647)) (lf 3490065)) (node (node (lf 51129237069845) (lf 1116978477548273692) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198940) (lf 1099000916973879352) (lf 138551150198940) (lf 138551150198940)) (node (lf 13429788191944845590572) (lf 990893079266000952) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277139)) (node (node (lf 12953329821) (lf 136351119769646) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 134153237332072) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986667575) (lf 837759151089598488))) (node (node (node (lf 24740957921293) (lf 13826023502) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213631667) (lf 9298167937122211463254) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 6789167508031340363788) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 1677910023) (lf 83566373732376) (lf 1677910023) (lf 1677910023)) (node (lf 1116998273120780440) (lf 860288695038050342) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990851) (lf 9002812842170206535722) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 121506840682637) (lf 123155772080156) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 909834889686761540) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 1098981670956761148) (lf 16175194343) (lf 16175194343)) (lf 3342701)) (node (node (lf 1315106070263595012) (lf 13825065012) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8781650092016033906830) (lf 828743699054886920) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943288) (lf 864780749122306076)))) (node (node (node (node (lf 1204363) (lf 123158389325868) (lf 1204363) (lf 1204363)) (node (lf 837765199679471754) (lf 117660227125306) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787653) (lf 891810587452260360) (lf 14832787653) (lf 14832787653)) (lf 16980599019)) (node (node (lf 9731956875) (lf 1080987066810892384) (lf 9731956875) (lf 9731956875)) (node (lf 7852236853) (lf 12818513928) (lf 7852236853) (lf 7852236853)) (node (lf 139103053766813) (lf 891789697939456012) (lf 139103053766813) (lf 139103053766813)) (lf 8658067521)) (node (node (lf 48930482233353) (lf 105563317338136) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738222026805) (lf 122606955855914) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 1062942977796407338) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 1319067) (lf 131948911951916) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 111063492919370) (lf 127008023109831) (lf 127008023109831)) (lf 111830139851395719213236274) (lf 3359103))) (node (node (node (lf 13221601413) (lf 138549404860468) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 8265123235300205346880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 103361072824328) (lf 1761367) (lf 1761367)) (lf 114852565098911132447113276)) (node (node (lf 1204243) (lf 1008885487811002384) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 882810539720867852) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321753) (lf 6789203541226405904404) (lf 6510321753) (lf 6510321753)) (lf 17248821441)) (node (node (lf 6107144219) (lf 9298122867041077215256) (lf 6107144219) (lf 6107144219)) (node (lf 33538661785629) (lf 122607492726834) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726059) (lf 1098976173398622258) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 2214830105) (lf 1008919572671741996) (lf 2214830105) (lf 2214830105)) (node (lf 729157) (lf 12818645080) (lf 729157) (lf 729157)) (lf 13724918087124272316468) (lf 13087408144))) (node (node (node (lf 2885902347) (lf 1116999922454822970) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 131956025983066) (lf 1974417) (lf 1974417)) (node (lf 5973401625) (lf 1062970465587003400) (lf 5973401625) (lf 5973401625)) (lf 9445872513900345131228)) (node (node (lf 29138736029701) (lf 136349106503696) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279119897) (lf 909832138022010900) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892581) (lf 81370840498196) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 51131384569869) (lf 864776894657495068) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 1004413780195098684) (lf 516155) (lf 516155)) (node (lf 1135039063399416036) (lf 8707854095871248138296) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 15100813465) (lf 12214255668) (lf 15100813465) (lf 15100813465)) (node (lf 981897982089117834) (lf 765688905285599240) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130743) (lf 927848735823216664))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376418857106) (lf 12818645087) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 8707628891700623392780) (lf 138003407855819) (lf 138003407855819)) (lf 2105567)) (node (node (lf 5838921751) (lf 963853888912719896) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 105014501244966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315726437) (lf 8117396148228301717546) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 121508719730829) (lf 9150512887853136592924) (lf 121508719730829) (lf 121508719730829)) (node (lf 17248559293) (lf 107764958036036) (lf 17248559293) (lf 17248559293)) (node (lf 16040943791) (lf 1098981670956892220) (lf 16040943791) (lf 16040943791)) (lf 3424627)) (node (node (lf 1324114369164197927) (lf 16107044916) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7584096335) (lf 990873288056143880) (lf 7584096335) (lf 7584096335)) (lf 113643749955257345633878072) (lf 981874339434151964))))) (node (node (node (node (node (lf 155655) (lf 10939170860) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 1135030259721961524) (lf 15503646887) (lf 15503646887)) (node (lf 925713) (lf 846770192460890120) (lf 925713) (lf 925713)) (lf 1153058410315284664)) (node (node (lf 85771571798154) (lf 16913031292) (lf 85771571798154) (lf 85771571798154)) (node (lf 4094074931) (lf 122606686879752) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956382669815962) (lf 6936804511016068513804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 12282159251) (lf 864774695634239512) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 1099000915765919782) (lf 138001394393267) (lf 138001394393267)) (node (lf 893029) (lf 846770194340085802) (lf 893029) (lf 893029)) (lf 3375405)) (node (node (lf 8117414155484147122316) (lf 819750793317302316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 1062957277017636932) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 107759119564868) (lf 1974385) (lf 1974385)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009387) (lf 9298167921729048674362) (lf 4094009387) (lf 4094009387)) (node (lf 16443400341) (lf 891813885987192840) (lf 16443400341) (lf 16443400341)) (lf 16846250203)) (node (node (lf 11745222791) (lf 1135043456478969976) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 12818645000) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 8707854071681992327180) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 84628054252200188107194376) (lf 9298023787849274884120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064504349) (lf 1004406082942500914) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365720617126) (lf 828760194950823986) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359035)) (node (node (lf 1269911) (lf 12482723884) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 1062972121162809418) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577880243) (lf 3539327))) (node (node (node (lf 11208351879) (lf 981884785264377910) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 119860592590926) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 107759119400968) (lf 118211661586583) (lf 118211661586583)) (lf 139105067180221)) (node (node (lf 10403094675) (lf 1008885487811067920) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 122604942458892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095008) (lf 9002812830075578630164) (lf 123709958095008) (lf 123709958095008)) (lf 3293443)) (node (node (lf 12550643867) (lf 9298275989428408090648) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 1004410481391730744) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772246187) (lf 846777891995222072) (lf 15772246187) (lf 15772246187)) (lf 3260741)) (node (node (lf 4362346521) (lf 1117015860944044076) (lf 4362346521) (lf 4362346521)) (node (lf 7046995977) (lf 134153237332056) (lf 7046995977) (lf 7046995977)) (lf 16980582645) (lf 734172511369134104))) (node (node (node (lf 11476787339) (lf 927848738507571264) (lf 11476787339) (lf 11476787339)) (node (lf 30240126951443) (lf 138553498501216) (lf 30240126951443) (lf 30240126951443)) (node (lf 8120901657) (lf 6272559594774731063308) (lf 8120901657) (lf 8120901657)) (lf 9445872510601273245884)) (node (node (lf 10537312403) (lf 8855446040869469945872) (lf 10537312403) (lf 10537312403)) (node (lf 12416639129) (lf 1004423673115541524) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 6936741474914936373286) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 103914386186389) (lf 102265050841116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 1004423675799896124) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 882808886963765308) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1368227) (lf 1008908577555300404) (lf 1368227) (lf 1368227)) (node (lf 5302214671) (lf 76971719622664) (lf 5302214671) (lf 5302214671)) (lf 16577650871) (lf 1080953530968047640)))) (node (node (node (node (lf 1204357) (lf 102265520603180) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 990885382684229640) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2056315)) (node (node (lf 3154255887) (lf 1117005970372755534) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 107764957872136) (lf 7852171315) (lf 7852171315)) (node (lf 68725718605853) (lf 846753701665669132) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 14429905047) (lf 1080947480969248792) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 909832139498405930) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 7305793452179133595690) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 270351) (lf 102258474123308) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 909835989198389318) (lf 1663171) (lf 1663171)) (node (lf 16175194349) (lf 108858631192646) (lf 16175194349) (lf 16175194349)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 102265520603188) (lf 1409392645) (lf 1409392645)) (node (lf 4094009357) (lf 123158187999296) (lf 4094009357) (lf 4094009357)) (node (lf 16443285653) (lf 990893079265738760) (lf 16443285653) (lf 16443285653)) (lf 68727329366109)) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 129757338238984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 6936723450620822208532) (lf 778327) (lf 778327)) (lf 17249050849)) (node (node (lf 87971199107220) (lf 123155503644696) (lf 87971199107220) (lf 87971199107220)) (node (lf 68723570860061) (lf 909832140035276850) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 8117414167024857743410) (lf 7449976939) (lf 7449976939)) (lf 3506491)) (node (node (lf 1237135) (lf 13825065004) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 1004423677276291154) (lf 7047012421) (lf 7047012421)) (lf 2007157) (lf 89619861700624))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 138552290541646) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951382) (lf 1062958370958917640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224653533)) (node (node (lf 14161207443) (lf 8265006115321614434320) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 860278798225293332) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 8707691946493453205524) (lf 843877) (lf 843877)) (lf 3260685)) (node (node (lf 14698373275) (lf 10469343260) (lf 14698373275) (lf 14698373275)) (node (lf 138551351550138) (lf 122607895380024) (lf 138551351550138) (lf 138551351550138)) (node (lf 110016824881924623630630956) (lf 882806689014251576) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260747)) (node (node (lf 6510092321) (lf 119858445107246) (lf 6510092321) (lf 6510092321)) (node (lf 7047159817) (lf 1062972122370768988) (lf 7047159817) (lf 7047159817)) (lf 2023543) (lf 89620398637080))) (node (node (node (lf 13624500363) (lf 1080971125838446656) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158069854226) (lf 9150548944137946316878) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 67626072694811) (lf 8707529812508821061644) (lf 67626072694811) (lf 67626072694811)) (lf 1007727)) (node (node (lf 702645114753925252) (lf 8264843990133075312664) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711688377) (lf 1099000914557960212) (lf 16711688377) (lf 16711688377)) (node (lf 1990891) (lf 1098969576328986662) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 88521223348365) (lf 113260167282716) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 1098983325056270396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927727) (lf 990895278289256508) (lf 7449927727) (lf 7449927727)) (lf 3342691)) (node (node (lf 160535408967724) (lf 1080969471201902644) (lf 160535408967724) (lf 160535408967724)) (node (lf 999912930287337614) (lf 1098955282677071880) (lf 999912930287337614) (lf 999912930287337614)) (lf 66528306077753) (lf 89620667072540)))) (node (node (node (node (lf 1204359) (lf 117658683621420) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383498) (lf 136351656640566) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16309215443) (lf 828760191729549320) (lf 16309215443) (lf 16309215443)) (lf 8255266875)) (node (node (lf 3154239495) (lf 1080983768276009050) (lf 3154239495) (lf 3154239495)) (node (lf 7852204085) (lf 111063492804616) (lf 7852204085) (lf 7852204085)) (node (lf 123709890977949) (lf 7305793435686459179020) (lf 123709890977949) (lf 123709890977949)) (lf 8658067577)) (node (node (lf 31337759285257) (lf 8855256894083166552088) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 122606955724842) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 93465468403754) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 188431) (lf 117653515960364) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 108864469794886) (lf 15369543813) (lf 15369543813)) (node (lf 7852679251) (lf 1062970465587101788) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 123156241842228) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 8265069192104676802624) (lf 1433647) (lf 1433647)) (node (lf 134154513055892) (lf 891816085010481160) (lf 134154513055892) (lf 134154513055892)) (lf 114852675792889672658419772)) (node (node (lf 9731956877) (lf 79168327221264) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 1004396184787566604) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 765693307493105684) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 101165808427156) (lf 8265069170114444247064) (lf 101165808427156) (lf 101165808427156)) (node (lf 35738221912093) (lf 122607492595762) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 882803389405626418) (lf 16040960235) (lf 16040960235)) (lf 3408193)) (node (node (lf 1826959) (lf 16107044908) (lf 1826959) (lf 1826959)) (node (lf 7047159879) (lf 1099000918718709842) (lf 7047159879) (lf 7047159879)) (lf 66528306044981) (lf 864780748316999696))) (node (node (node (lf 2885787659) (lf 1008913531397734458) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 136353804124246) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769431) (lf 6980042760) (lf 66526963769431) (lf 66526963769431)) (lf 139104664527037)) (node (node (lf 1220629) (lf 119856431841296) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1004406080929234964) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 846758100785922068) (lf 942183) (lf 942183)) (lf 3178773)) (node (node (lf 33537050976269) (lf 1134992876326191132) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551351550108) (lf 882810542942093372) (lf 138551351550108) (lf 138551351550108)) (node (lf 13429788193594314358828) (lf 101162049798200) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293523)) (node (node (lf 15100813469) (lf 138550143057966) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 134155384815720) (lf 129207314800843) (lf 129207314800843)) (lf 16712130803) (lf 878304192119652376))) (node (node (node (lf 80999653353768227677749252) (lf 14362894422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 9298276023513268551766) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 6936741460621285212172) (lf 121510733439131) (lf 121510733439131)) (lf 2105595)) (node (node (lf 3691192343) (lf 819738698689380376) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1004406082137194534) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 6936804527508742930474) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 103914386137229) (lf 131951865233436) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 1004413780731969604) (lf 12953559225) (lf 12953559225)) (node (lf 16175194319) (lf 990895279094595644) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 1368103) (lf 14362001460) (lf 1368103) (lf 1368103)) (node (lf 794703) (lf 846758097832804360) (lf 794703) (lf 794703)) (lf 113643749955258445950812216) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 131952334995500) (lf 1335435) (lf 1335435)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482323) (lf 97863514603528) (lf 16443482323) (lf 16443482323)) (lf 16980599003)) (node (node (lf 9731956871) (lf 1117015865977405536) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 6376062984) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980386013) (lf 891789699013197836) (lf 16980386013) (lf 16980386013)) (lf 8658034801)) (node (node (lf 48932092846089) (lf 7896071238244798824472) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026797) (lf 1062972119015325738) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911015) (lf 9003074050948594499626) (lf 16040911015) (lf 16040911015)) (lf 3408183)) (node (node (lf 1319063) (lf 138546787024940) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 122609103208522) (lf 118211393151111) (lf 118211393151111)) (lf 16577896691) (lf 3383707))) (node (node (node (lf 13221666949) (lf 138546787147828) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 8855446067257749012544) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 1062952873400696840) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792886373586534460)) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 891817738975625228) (lf 135801968320663) (lf 135801968320663)) (node (lf 8657838173) (lf 6936777493816350752788) (lf 8657838173) (lf 8657838173)) (lf 9482761497348356702400)) (node (node (lf 3959644179) (lf 9150566928849641881624) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 1062972119552196658) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 9003001997752602951730) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 2214830097) (lf 1008923970718318636) (lf 2214830097) (lf 2214830097)) (node (lf 860229) (lf 6980100184) (lf 860229) (lf 860229)) (lf 13724936101522781798452) (lf 927831143100301328))) (node (node (node (lf 9597722763) (lf 1135009371618508858) (lf 9597722763) (lf 9597722763)) (node (lf 16174817425) (lf 136354072559706) (lf 16174817425) (lf 16174817425)) (node (lf 66526426882073) (lf 1098999263142838280) (lf 66526426882073) (lf 66526426882073)) (lf 9445872513900345131196)) (node (node (lf 10182728842672787832836) (lf 138548129792016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 1004413777510744084) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 1062930883168370708) (lf 1925349) (lf 1925349)) (lf 3375385)) (node (node (lf 85835946946058649289785356) (lf 10469408796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1004418178241675324) (lf 516151) (lf 516151)) (node (lf 131957302051044) (lf 9003002001051137835064) (lf 131957302051044) (lf 131957302051044)) (lf 3178845)) (node (node (lf 12953329809) (lf 1080963973643681844) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576127045770) (lf 828739301008310280) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880279) (lf 963859940656201752))) (node (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 105012755791880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 9002776796880513089548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105535)) (node (node (lf 10268893331) (lf 1008889885857513496) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 122606687289382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 828755796904312874) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 6936696433977169445004) (lf 8265105201110486532124) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559289) (lf 122608700555332) (lf 17248559289) (lf 17248559289)) (node (lf 16040911055) (lf 9003074060844199149628) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 1324114369164140550) (lf 16643981364) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6510206993) (lf 81370839941128) (lf 6510206993) (lf 6510206993)) (lf 136905775554745) (lf 1008895937198424092))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 4496719916) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096273) (lf 882798990016725000) (lf 7584096273) (lf 7584096273)) (lf 136905708437688)) (node (node (lf 85771370446980) (lf 963883583041880142) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661834773) (lf 105014769303560) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 8117396131735627300876) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 14429642899) (lf 10200973336) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 1004403883382341674) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 846770195413827626) (lf 7852564549) (lf 7852564549)) (lf 3391789)) (node (node (lf 8117414157133615890572) (lf 837765192095219756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 1062972120760156228) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 1062957271447437380) (lf 62129856946281) (lf 62129856946281)) (lf 3424633))) (node (node (node (lf 1089541) (lf 13087653934) (lf 1089541) (lf 1089541)) (node (lf 3020251149) (lf 113262583201856) (lf 3020251149) (lf 3020251149)) (node (lf 16443482309) (lf 909828284765110280) (lf 16443482309) (lf 16443482309)) (lf 16846250171)) (node (node (lf 13892706439) (lf 83572547584016) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 6980100104) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1062926485121990668) (lf 1826911) (lf 1826911)) (lf 8657838145)) (node (node (lf 101715094462613) (lf 113259898847256) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860085) (lf 882810542271004722) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121032805) (lf 8707691962986127622194) (lf 8121032805) (lf 8121032805)) (lf 3391803)) (node (node (lf 1269903) (lf 12885426220) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 1099000918181838922) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846315731) (lf 89620667195420))) (node (node (node (lf 13355835527) (lf 1008913531129298998) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 123159127523406) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164759) (lf 1062957271447273480) (lf 135804116164759) (lf 135804116164759)) (lf 139105067049149)) (node (node (lf 12013707411) (lf 1134986279256490000) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 105012756545548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 6936804515414115024916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163)) (node (node (lf 14698127515) (lf 85765396987932) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 105015709204536) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224444023324234301610) (lf 8707709980683172020280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509)) (node (node (lf 6509830169) (lf 1135043453861691436) (lf 6509830169) (lf 6509830169)) (node (lf 860249) (lf 134155384815704) (lf 860249) (lf 860249)) (lf 16712114405) (lf 89620398571544))) (node (node (node (lf 13624270987) (lf 981890282822516800) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 136355548954736) (lf 32439150206995) (lf 32439150206995)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (lf 1056891)) (node (node (lf 10537345173) (lf 7084252369413516525592) (lf 10537345173) (lf 10537345173)) (node (lf 16711622839) (lf 105013293416468) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 6789203551122010554406) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 105015977771068) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 882808888037507132) (lf 7584211023) (lf 7584211023)) (lf 3162467)) (node (node (lf 1400995) (lf 1135009369000722484) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 990868890009567240) (lf 131405532717255) (lf 131405532717255)) (lf 9150697582724241866934) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 102259078152236) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 117659958689846) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 93465468026888) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389615707)) (node (node (lf 5301739535) (lf 1008923977362178134) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 122608700391432) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 846753702739410956) (lf 68725987057693) (lf 68725987057693)) (lf 1958079)) (node (node (lf 7896026202252887867526) (lf 1116976278525083672) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 1004413778987139114) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 882798992432857130) (lf 15906676933) (lf 15906676933)) (lf 3440943)) (node (node (lf 221207) (lf 105557411659820) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 108864469663814) (lf 1728707) (lf 1728707)) (node (lf 17248952557) (lf 1062958370959196230) (lf 17248952557) (lf 17248952557)) (lf 3187075))) (node (node (node (lf 106501) (lf 1335348) (lf 106501) (lf 106501)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (node (lf 134155184259268) (lf 101162049536008) (lf 134155184259268) (lf 134155184259268)) (lf 68727329366077)) (node (node (lf 1140973581) (lf 85771570872336) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 134153237331976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 6567806583544469602324) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 828750302635278484) (lf 131951596797976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738221977645) (lf 1004413779524010034) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315742795) (lf 846774593460338738) (lf 7315742795) (lf 7315742795)) (lf 3522875)) (node (node (lf 1564823) (lf 14362001452) (lf 1564823) (lf 1564823)) (node (lf 4765294601) (lf 115461539561554) (lf 4765294601) (lf 4765294601)) (lf 66528306159669) (lf 89619861766160))) (node (node (node (lf 891803995751956615) (lf 864793393975787578) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1974447) (lf 119861129461846) (lf 1974447) (lf 1974447)) (node (lf 1108007568553853078) (lf 111056580591624) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224653501)) (node (node (lf 12013756563) (lf 9298023783451228373008) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1004396185324437524) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 9002839851673342902292) (lf 876645) (lf 876645)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 981870486713892892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 1062972119954849848) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429734148749317144620) (lf 8707746009480191049784) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3342667)) (node (node (lf 10805813401) (lf 123156980039726) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 129755190755432) (lf 58829979639883) (lf 58829979639883)) (lf 8121147479) (lf 107212584681496))) (node (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 11289920815357093109778) (lf 8855446074954330406990) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 104576584825608357357961242) (lf 6936723446222775697420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 974959)) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 136902151184537) (lf 860285396503117862) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925315) (lf 6789203553321033809962) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 103914654638229) (lf 117658213859356) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 891820491177246788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 103361073053756) (lf 7449731119) (lf 7449731119)) (lf 3178861)) (node (node (lf 160535408902148) (lf 1116998268757737524) (lf 160535408902148) (lf 160535408902148)) (node (lf 1071978770998050958) (lf 765693303332175880) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528305946681) (lf 819744752848519196)))) (node (node (node (node (lf 1335431) (lf 119857706909740) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 105565599039546) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 846774590507466760) (lf 14698569875) (lf 14698569875)) (lf 8255135803)) (node (node (lf 5301723143) (lf 1117012567442522202) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 122609103093768) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353243) (lf 882782498684698636) (lf 16980353243) (lf 16980353243)) (lf 8658067569)) (node (node (lf 48929945329673) (lf 9150404799263056248856) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1004423674591936554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1062942977796276266) (lf 7047274535) (lf 7047274535)) (lf 3375413)) (node (node (lf 778263) (lf 119852807651372) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 1062972120894373958) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852679219) (lf 1098999263142936668) (lf 7852679219) (lf 7852679219)) (lf 3416479))) (node (node (node (lf 565253) (lf 123158389325876) (lf 565253) (lf 565253)) (node (lf 25841409253391) (lf 8265105220901695832128) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269451923604) (lf 103359999082504) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 114852675792889672658288700)) (node (node (lf 10805715085) (lf 9664036880) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1004400582834143244) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 8707628896098669903892) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 1269787) (lf 9150512885654113337368) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 1004423675128807474) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 882803390479368242) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 16643981356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973270537) (lf 120959097602136) (lf 5973270537) (lf 5973270537)) (lf 68727329300533) (lf 878307490117713936))) (node (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 138552827412566) (lf 1581201) (lf 1581201)) (node (lf 53332287348761) (lf 129749620555784) (lf 53332287348761) (lf 53332287348761)) (lf 139104664395965)) (node (node (lf 29138736029715) (lf 123154966773776) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953542169) (lf 882810540257738772) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 9002857866071852417044) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1004410481660166204) (lf 1564735) (lf 1564735)) (node (lf 139104396091627) (lf 1062950674377670712) (lf 139104396091627) (lf 139104396091627)) (lf 3424599)) (node (node (lf 10805780625) (lf 837769590141796404) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 1099008066416705644) (lf 120410416439435) (lf 120410416439435)) (lf 16712130791) (lf 10939990040))) (node (node (node (lf 9887652990688889487364) (lf 14631329882) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 8855446081551400173658) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 765688908372852748) (lf 138003542139083) (lf 138003542139083)) (lf 2105591)) (node (node (lf 5838675991) (lf 864774695634173976) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 882810541465698342) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 7231952432688632627242) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 121506572181645) (lf 136349911810076) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 945863686705791044) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194287) (lf 9003002003250161090620) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 30239724199943) (lf 14630469684) (lf 30239724199943) (lf 30239724199943)) (node (lf 925775) (lf 891794094777597960) (lf 925775) (lf 925775)) (lf 113643491687329514818043960) (lf 10469531676)))) (node (node (node (node (lf 1597579) (lf 136350381572140) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 131953878499386) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832787605) (lf 1098976173398310920) (lf 14832787605) (lf 14832787605)) (lf 16980598971)) (node (node (lf 13892722831) (lf 1135030264486920288) (lf 13892722831) (lf 13892722831)) (node (lf 7852171285) (lf 14965997576) (lf 7852171285) (lf 7852171285)) (node (lf 15101304989) (lf 990868890010189836) (lf 15101304989) (lf 15101304989)) (lf 8658034785)) (node (node (lf 84628054252200188107210772) (lf 8265006119719660945432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 1004403883919212594) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 6936804531906789441586) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 1319055) (lf 837769590141796396) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 1004423676739420234) (lf 127007486173319) (lf 127007486173319)) (lf 16443662547) (lf 3441023))) (node (node (node (lf 1105927) (lf 837769597188259894) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 9298167925027583557696) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587159) (lf 891820483057057800) (lf 48934106587159) (lf 48934106587159)) (lf 139105067245805)) (node (node (lf 5570207763) (lf 864770297587728400) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1004413776973873164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321697) (lf 801722103438393364) (lf 6510321697) (lf 6510321697)) (lf 3162371)) (node (node (lf 6107389979) (lf 8855446045267516456984) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 1099000916571226162) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 1098976173398753330) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 4362346525) (lf 1117010363385823276) (lf 4362346525) (lf 4362346525)) (node (lf 565257) (lf 14966128728) (lf 565257) (lf 565257)) (lf 139104933028083) (lf 1008895936393117712))) (node (node (node (lf 10403029131) (lf 12886237248) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 138553095848026) (lf 131954281660560) (lf 131954281660560)) (node (lf 8120967257) (lf 129749620686856) (lf 8120967257) (lf 8120967257)) (lf 9445872513900345000124)) (node (node (lf 10182836929063844724740) (lf 8265069165716397735952) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526455) (lf 1004418175557320724) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 1098959680724205588) (lf 1990885) (lf 1990885)) (lf 3408153)) (node (node (lf 85837127663781805736280084) (lf 1008892084880834588) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 105015977639996) (lf 516143) (lf 516143)) (node (lf 138554573168874) (lf 1062950674377801784) (lf 138554573168874) (lf 138554573168874)) (lf 3293533)) (node (node (lf 15100813457) (lf 1116992771199516724) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173196812426) (lf 846753699786227720) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880247) (lf 963877532842246168))) (node (node (node (lf 702640716170477700) (lf 16107462768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825639475) (lf 105013292728328) (lf 3825639475) (lf 3825639475)) (node (lf 8191345281055680184474) (lf 6789203536828359393292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 10268893319) (lf 1116976278525018136) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 105014501376038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 860261) (lf 8707691958588081111082) (lf 860261) (lf 860261)) (lf 3211559)) (node (node (lf 8117288054694580748428) (lf 9298167905236374257692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 1004423676336767044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911023) (lf 891820484265033796) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 12282355879) (lf 16912449588) (lf 12282355879) (lf 12282355879)) (node (lf 7583948817) (lf 1062930883167813640) (lf 7583948817) (lf 7583948817)) (lf 141303956283577) (lf 1080953531236483100))))) (node (node (node (node (node (lf 1106053) (lf 100066497314860) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 8265006136212335362102) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 891806189405683720) (lf 1728595) (lf 1728595)) (lf 140754200477880)) (node (node (lf 85771571798148) (lf 1008919579315667022) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524299827) (lf 105015306240008) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 8707691942095406694412) (lf 68725987057755) (lf 68725987057755)) (lf 2023647)) (node (node (lf 12282159239) (lf 963853888912785432) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 882810541734133802) (lf 138001394393259) (lf 138001394393259)) (node (lf 958565) (lf 8707709972986590625834) (lf 958565) (lf 958565)) (lf 3457325)) (node (node (lf 270363) (lf 11677319212) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1098986074036666436) (lf 1614019) (lf 1614019)) (node (lf 7584194665) (lf 990899677141106756) (lf 7584194665) (lf 7584194665)) (lf 3449251))) (node (node (node (lf 872488965) (lf 1116999921649516590) (lf 872488965) (lf 872488965)) (node (lf 7315234859) (lf 117660629778496) (lf 7315234859) (lf 7315234859)) (node (lf 14832672917) (lf 945857082320945160) (lf 14832672917) (lf 14832672917)) (lf 16846119099)) (node (node (lf 13892968591) (lf 7895891089861657165840) (lf 13892968591) (lf 13892968591)) (node (lf 65424633159703) (lf 14966128648) (lf 65424633159703) (lf 65424633159703)) (node (lf 794719) (lf 1098955282677825548) (lf 794719) (lf 794719)) (lf 17249050873)) (node (node (lf 101715631349909) (lf 117657945423896) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064438813) (lf 1004410480989077554) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121098345) (lf 9002839868166017318962) (lf 8121098345) (lf 8121098345)) (lf 3440955)) (node (node (lf 1564827) (lf 1008911876090232876) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 115461539430482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315699) (lf 10939293740))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 131955220676686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 108857557303304) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224719085)) (node (node (lf 14161191059) (lf 105562780467216) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 122604942589964) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 8117396136133673811988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 14698111123) (lf 837755296490553372) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 122607895248952) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941613) (lf 9002857885863061717048) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 4362346513) (lf 1135002771930906670) (lf 4362346513) (lf 4362346513)) (node (lf 729097) (lf 120959097700444) (lf 729097) (lf 729097)) (lf 16980549861) (lf 107212584615960))) (node (node (node (lf 11476885643) (lf 1008911880586788928) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 138554572243056) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 6936642381429482881036) (lf 51133398278219) (lf 51133398278219)) (lf 1056887)) (node (node (lf 10268876933) (lf 85772107743256) (lf 10268876933) (lf 10268876933)) (node (lf 136901614297241) (lf 122605479460884) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 6936777503711955402790) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 121506572230797) (lf 8265006121918684200988) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 122608163815484) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 8707746011679214305340) (lf 7584210991) (lf 7584210991)) (lf 3195235)) (node (node (lf 1466531) (lf 12885426228) (lf 1466531) (lf 1466531)) (node (lf 131405532684431) (lf 76972793364488) (lf 131405532684431) (lf 131405532684431)) (lf 2039929) (lf 1134996726496591896)))) (node (node (node (node (lf 1597573) (lf 105564055535660) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668770955282) (lf 1062942977795899400) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615675)) (node (node (lf 3154239499) (lf 1117010368419266646) (lf 3154239499) (lf 3154239499)) (node (lf 4094107701) (lf 108864469516296) (lf 4094107701) (lf 4094107701)) (node (lf 1567320846489067548) (lf 8707709956493916209164) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 1827007)) (node (node (lf 1253401) (lf 7084369463003828371480) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 1004418177033715754) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 8707746001783609655338) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 221199) (lf 426028) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 122608834773062) (lf 1613893) (lf 1613893)) (node (lf 140753663541484) (lf 129749620686936) (lf 140753663541484) (lf 140753663541484)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 117658683621428) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 136352327729216) (lf 7315234829) (lf 7315234829)) (node (lf 120960373522580) (lf 1062950674377408520) (lf 120960373522580) (lf 120960373522580)) (lf 68727329235005)) (node (node (lf 1140957193) (lf 8264843985735028801552) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 134155384815624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 6789167512429386874900) (lf 1843423) (lf 1843423)) (lf 17249018097)) (node (node (lf 101165338640532) (lf 136349643374616) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738221977629) (lf 1004418177570586674) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742763) (lf 9002857882564526833714) (lf 7315742763) (lf 7315742763)) (lf 3350935)) (node (node (lf 1826967) (lf 14630469676) (lf 1826967) (lf 1826967)) (node (lf 860231) (lf 122609640210514) (lf 860231) (lf 860231)) (lf 68727329415221) (lf 819744752043212816))) (node (node (node (lf 1677860873) (lf 12483584058) (lf 1677860873) (lf 1677860873)) (node (lf 12953444497) (lf 123159664394326) (lf 12953444497) (lf 12953444497)) (node (lf 9076798001593970114710) (lf 1098989367538040840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224522429)) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 860285395295158292) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 846758099712180244) (lf 942181) (lf 942181)) (lf 3326221)) (node (node (lf 1286173) (lf 1008892084880769052) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 1098983324787834936) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314407980) (lf 891813888269008952) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162451)) (node (node (lf 10805813393) (lf 131953073193006) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 129757338239080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147447) (lf 878301993096364056))) (node (node (node (lf 24740152582155) (lf 13825761358) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816619585683) (lf 9150593980134220103758) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 6567806579146423091212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974943)) (node (node (lf 1677910035) (lf 9297861658262689251352) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 1004400584578973734) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 6936777505910978658346) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 103914654638221) (lf 119857237147676) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705601568) (lf 1004411581708681284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 1062952873400926268) (lf 16175194347) (lf 16175194347)) (lf 3244397)) (node (node (lf 160535408967684) (lf 1135012667535654964) (lf 160535408967684) (lf 160535408967684)) (node (lf 1071978770998018190) (lf 801722100888010760) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66527500640313) (lf 837759151358033948)))) (node (node (node (node (lf 1597575) (lf 123156241842220) (lf 1597575) (lf 1597575)) (node (lf 129204361715851) (lf 8265006138411358617658) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 882803388063301640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599027)) (node (node (lf 5301985295) (lf 1135026963804553306) (lf 5301985295) (lf 5301985295)) (node (lf 4094074901) (lf 122609640030216) (lf 4094074901) (lf 4094074901)) (node (lf 14832853149) (lf 882782499758440460) (lf 14832853149) (lf 14832853149)) (lf 8658067553)) (node (node (lf 48932092846101) (lf 102264782405656) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 105014769811498) (lf 1548349) (lf 1548349)) (node (lf 7986798631) (lf 990885383489945642) (lf 7986798631) (lf 7986798631)) (lf 3391797)) (node (node (lf 86441664369572614215221262) (lf 123151745187884) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 1099000917913403462) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 1099008059235991656) (lf 7718199347) (lf 7718199347)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 131952334995508) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 9150548936441364922432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134155184144532) (lf 990895278289027080) (lf 134155184144532) (lf 134155184144532)) (lf 114852675792889672121417788)) (node (node (lf 87970662170764) (lf 927820693310373904) (lf 87970662170764) (lf 87970662170764)) (node (lf 100617327796375) (lf 1004406080392364044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 9002776801278559600660) (lf 1843297) (lf 1843297)) (lf 17248952513)) (node (node (lf 3959660571) (lf 8043744270026546003992) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 105015306682418) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 891810589734125618) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 1318945) (lf 16912449580) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 122610311200856) (lf 7047012361) (lf 7047012361)) (lf 13724936103172250681444) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 1116994973108994106) (lf 5033287691) (lf 5033287691)) (node (lf 1974465) (lf 123159932829786) (lf 1974465) (lf 1974465)) (node (lf 8120901719) (lf 134148203937800) (lf 8120901719) (lf 8120901719)) (lf 139104127525053)) (node (node (lf 29139004497941) (lf 131951059927056) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 1004410478975811604) (lf 66524816023605) (lf 66524816023605)) (node (lf 13060808272824844976194) (lf 990873288056700948) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3293461)) (node (node (lf 51131384569877) (lf 837755296490618908) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 1004411581171810364) (lf 532543) (lf 532543)) (node (lf 139104396091621) (lf 1098979471933505592) (lf 139104396091621) (lf 139104396091621)) (lf 3539287)) (node (node (lf 12953329817) (lf 864791188308672564) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173398212802) (lf 666609712007053320) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130775) (lf 13087473688))) (node (node (node (lf 9887652997285959254020) (lf 15033720928) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089971177395601554) (lf 9298276029010826690656) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 765688909446594572) (lf 121510733373595) (lf 121510733373595)) (lf 2105583)) (node (node (lf 3691175955) (lf 10200907800) (lf 3691175955) (lf 3691175955)) (node (lf 32439015923739) (lf 1004410480183771174) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 828755795830571050) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 121508719730837) (lf 138548935098396) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559201) (lf 1004418178778546244) (lf 12953559201) (lf 12953559201)) (node (lf 16040943823) (lf 1062952873401057340) (lf 16040943823) (lf 16040943823)) (lf 3539313)) (node (node (lf 56628540203047) (lf 15033172020) (lf 56628540203047) (lf 56628540203047)) (node (lf 647185) (lf 81369766199304) (lf 647185) (lf 647185)) (lf 113643749955258445145505848) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 136352529055788) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 136351925076026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400389) (lf 846777889042399240) (lf 16443400389) (lf 16443400389)) (lf 16846315739)) (node (node (lf 11745222795) (lf 1117024659922944112) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 120959097602056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218653) (lf 76972793987084) (lf 139103322218653) (lf 139103322218653)) (lf 8658034753)) (node (node (lf 84628054252196339615170568) (lf 8855301930079440338968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 860290894866645042) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 828760193877082162) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 1564833) (lf 12214255660) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 111063493050442) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16443662515) (lf 3473791))) (node (node (node (lf 2617319431) (lf 864791194952532022) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 9150666030031676768320) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 107758045659144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105067245757)) (node (node (lf 5570453523) (lf 9664102416) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1004418175020449804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 801722104512135188) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3195139)) (node (node (lf 10537361555) (lf 9298167903037351002136) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 1004406083345154104) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 846777890921480248) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 6509830173) (lf 1008926169741606956) (lf 6509830173) (lf 6509830173)) (node (lf 7047159877) (lf 129755190755416) (lf 7047159877) (lf 7047159877)) (lf 16712114419) (lf 1080953530431176720))) (node (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 134148204068872) (lf 6510288921) (lf 6510288921)) (lf 9445872513899808129212)) (node (node (lf 10182836931262867980292) (lf 8855364976076177129488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719513) (lf 105013293285396) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876163) (lf 9003001981259928535060) (lf 1876163) (lf 1876163)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 1134992876326256668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 122608163684412) (lf 1581247) (lf 1581247)) (node (lf 138554371817700) (lf 1098979471933636664) (lf 138554371817700) (lf 138554371817700)) (lf 3318163)) (node (node (lf 15101075617) (lf 1135007169977434164) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 882782497342062600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781975) (lf 981891931351760920))) (node (node (node (lf 702640716170477700) (lf 16107724912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579221) (lf 122605478772744) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 6936777489418304241676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 12282175639) (lf 95667712540696) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 1062972118746890278) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 9002839863767970807850) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 8117414157133615939732) (lf 9298275991627431346204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 107764958167108) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 891820485338775620) (lf 16040714415) (lf 16040714415)) (lf 3342709)) (node (node (lf 11745419399) (lf 1008919572671742004) (lf 11745419399) (lf 11745419399)) (node (lf 925793) (lf 1098959680723648520) (lf 925793) (lf 925793)) (lf 140754200477940) (lf 1116982328255512604))))))
set_option maxRecDepth 524288 in
private def p21494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c163ca87048ecb1e6c3b246c38f361b0a391c79b0e451c663cd87188ee71dcc3be46ef8f1a1bba255c78d09551d3e3c6874e8ce31e7c338476b8f4619c23b4c7a10ce11d9e3ce86708ecb1e6433845998ef2166226bc76709ad1bbe3b284d68ddb1dac26b46e98ed2135a0cbc6ef032d1b1e37681968d871ba40cb40058d8e001235fc6c300091af635f800489571af400242fb86b20bea17ec35905f911b6254846c887f12ac21f4441895611021e8c38307a1103e1c2840e9c6b079471a44a78396129a716c3611c59371e2588dc6899312bc2644e2186be388270cc4b31c31389e0f28e269c470d847114df58d4a37d26ffc38b1bfd38061c58e009c0716a47014df7871637da282c37f0a09378e2818de29bdf074c6f74df386b237ca6fcc38b1bf137b61c38dec9b9f0e1c6e74dbf86c236fa6d8c4991b61091e1b2824687e312d41f8421983ca086210ec1e50439086e0f2821a872b0e1c1ca447b896211ea1efc38b07bd0f661c583d887af0e2c1eb491583ce24521f5c4b507d50fa625a83e887df12d41f742bf86c60afa161c36305850b161b182c4862b0d8418a430f86c20c3a186c361061908160f18204843f079410f424580c60912139c1e704e509de0f38276882f0e3420b43a587120e92227c4b3089d1136259844c889712cc22542bd86c60af2160c363058109ee0f3827a84eb079c13a427983ce09e2110c1e504410e9e1c483a687470e241d1439f87120e7a1d0c38907410f6e1c583da87bb0e2c1ee44478966111a224c4b308910df61af837c890712c4241447f896211fa23ec4b108f9120625884809acb0e2c6b244c3895e130a260c4af0981131e25784c69c630e247184caf83ca32ba6eac4b31ba906160f381849bbb0d8c6ee46df8f0e1b7a71dc0e502551bae37581969c7313942e4471d8f0e1c7271bc043036938d611e8063043938ce2aa855709e938c60258521074d12fe0f3861d0c2e09ea051c0a3013e008a253c4a70d4a12fa262c49b098938be30d84990cb91b9e39e86e69c5b18741874c378ae215bc27a4bf986c603fc15e47858f0e1e125f2cc3717ca055c0ac8bd697cb2fe40a98be4986f2fcc5ee8155186d38ae11d821a9c5319d433e86589c4f0e2c2a184f49c4b00dc6e0431186c20c42094c1a302511c0639787008a3f147c28d86909c4718741884df18d5237c2710c6ad06f9387e045823886270d841894d7d86c218741894cf782860602657c54300d6087a4f6c6930b6218d24eec0530421275e2be857909e9243e029821289931ad4264490d921a360c1db8d7c921b0f0c1d68d8a92073004657811519ed240648789011206275c16d89dc92070b3c16989ec9203243c486890105a2240a70ec67d0ce6181a70dca5914ce121c52f4e198202112a1c8c02f072114060cc81a302550e4628083908e8b1d7c3a24e178332068c09846d78ebe1b5a70ac50b0ca6172236cc72f0db10fb6257809d07d9384e1af86b903be0df2708c6b9098d383e356865e8d2f159c1ae808b046d0dbe34b835703960cd41b74e0d8d320db2705c4ff0c5a1542704c6ff0de1381e1c484b509660e9a702c6b91c0901961238065014e0f6a388c78d0e21381625781df099104ce04e80b6825f04bc0cd81329c07034420b42ab86b60aaa6fac3571be9380603083d89bff05140a083d89bfb12cc0848023027e06d2384c79b0e1137ee0cf81b1016d1b8e3ca86e2935f186430b84f4810f252c24489ae8107020c00480869bf301841ed4663896a029c3314df780c20f723b0c7390ec61d826fac1cb06e10b7e07f81d705be04c26f9c615027a0bea312c3610c4a37c62b786909bdf12bc24e84c49bdb00ec1ca41858b52034413b4183830606640c24deb89fa07ba304c61d0d21181630486750c0937a635486589bcf1dbc3794de58c5615426f1c02d045e07c23c0c37f072104b60eb812c8edf1e043b74de18c5a16ea362c7450d8a377e37b81ec8d831b043be85ba9bbb178c08582c09bb70ef461447498e921e3437845058a0a00cc1c84dd9817a037a6ebc507053a07c26eac5e30216112a6e9c6f50dab1dcc36a4dd180ea0ff42a64dcf80720e526e6c0f50b9a04846e5c5f71b931b843b187889b8f186c23f4dc180be01f22a9c4af0991153e1c58dc0899b154c266854e9b8b371409380ea9b8b36ec0da812501d5370e29685509b83150c03583da9b7f18941874dbd80be08ec10e4dbb818603040da46638afe0fb2330c6610ce6198a6dcc049004536be0f38dae8f1f12d41f647518f1a1d2237fc78d0dfd1c4e36087508dfb1bf43c787129b6f1e3c37e46fb8f1a1bea2b0c1cf00f605f2084c1050212008a2aec56109b615726dac1070206008a6d9c0fd01f6008a6d8c61b028a11fa505c35706dd24560628276921f245450582d9059a243a505c91514160b2c490491585ae0b2416a8914848b078c12282189b5f03142cf82769b5b066c0d181809b5324bc530845514a536960e680ff026135960a0814507b9358e6d28d63078a35926d2c3bd077630e2138c1e309ca09c41024da39b4a36a46d14dab98fe0a2c6484da9852609f46974da5851e36926d3c67b0ce6050c1884da39b46369614c82831a4d368e68e828b1a8d36861ff83f51489367e02180470369367617180ff025d366e0148031005a2f5a6ccc1cb06d9) (q (ReplayFast.packedGroup 6 0x2a0478481ad089a28341af8a270cf6067c34f82ad08c21c645278731098a37bc1b68a55066e25b25c5c507051607ba595c4ad012e065a585c0bb0512374a56cc50717a12aee5628abb076e29ea020cad917162c2c5498b2b070208940298041051202ec7818f178d7e1bda784c36306ca2d3e290804b04092d265a48b4f178617ac5dc4b4f8bde17b45e84b49968a2d242f48b4e9e0f138c00882049ce714dc6fb4e678a0607c46f38dc29ba3399c3c043cf8de21bdc37987510d9a1dbc6e883ce9603015437b86cd00ed0d3e0a7834e95fb0d841b185a981a216a413d434f8c520d3a360c1ef0d821bd257cc36106ca3c4257ac36106ca39ca578c17306912bb62cf82749597014c03b4a8195022be456583c115e92b2e5788aed15fa0a24565828b1e112bf657e8b0115ea0efc57c4b0195fa2c045658f07006237ac37b86d701ba2be408a8a809e2b05ec0a9895912ae0c7c4af4f1386c20d7c1a54b0195fa19ec344842b16022be42ff85e913f53c4602f82189ba703746e98dea9e1310ac5804af186c20d8c1af827504e63af42cf80b915962c0414e80310a0e07bc37b86f50dae1dcc06e8f09021e179c178890115e13c3e3b986f49e1b16542dc4f0b8ca60d2a784c36106c609d42c8859f0b722c02783c36106c602e405d827315d93c1619887748b47169c2d14f03806207a2780c50f1b9d3bfe2e085c713ad3bf633a844c9b73040409540cb836a032c6dc4efb8296189c23f4ef98b86180a77bc0990136008a77ac49d1c1b1ac4706477d826e183c17d41df83be1df2779c5e105893bc635885529ddf1be43764a7388c2115453942ad85a603cc2e782ac8837106c2414eed82ae05646344eeb890e12344a64ee98216113a067c4611b51032e06780cb03693b9e0e183310d320b541b64ee586c2050c0da4ee382860c4a770c04f1d153b7e35085490c1a121c31b479f8f3e127c7174e9d843a15dc74e4edd87f2292276dc57f014e0fba75cc0f91d713b660b68dba9daf3af46d14e8985fa3a245054e2b8396083418d8615027a38ac768c2fd1d131c943994e2f94ca0ffc530473780be1c1e29c821c8e07159c18d820d04621c0c38387090e6e08dc0c58e408f3f09643cf4a1f868a3a224e8c1cb1c551e7e46c8ed704ae093435481c907f63b442a385550b1627445248a2f136a022c3cf8a1f0436083476a831b00da02bc71587310e121c8c11b866b05f20bf409e8a5b1c5e194c4fd828b182138be24c84b51b6238bc21181828f3f18741a2879e9da33b5c1fd86a90f3629223cfc1431afa3b443cf821c9dab083418d82310e061c1c38487371da93b5e24f8a609dab08dc3348a0a9da7050c7114ed1834a38d41894ecf81c2039c0114ecd8822112a75fcebf028e09ca765c03f03f53b2602781209d7f061475f82749d8f150410f4ec581ae06e40ae4ec38c1a18da760c6e10e3d3afe2d3847e8a2f145c0fd4ebd818a09ca75dc10b08993abe10686971d5e0bf275cc5d105553ade00980ea8dbb1b740ad4eb581f217443b44eb3834a1e3a758c6e702bd3abe392870a9d5b1b7c3634eab86b21c8c36182fb01da097c1604ea988223752753c1cf02653a960e98e749d47074c2614ea183ba130a74fc6df0e6a0dc274ec5430f1d3a6e35a84c0887b1cbc09c860d032e10f42364e9983ba39da74bc2590ab93a5612b855c9d27282c0af8e918dca1ce2747c07b1bf93a3609f814100453a2e07981209d13050c6be4e87827e038c0bf4e858cea19f432f4e8380ee154436787709d0338bc211817e9cff176c34845a38b461a4273ec56d046d39ee0e88cf69cf312ac37881f09cef1aac2624e57866e395a73ac6b5098d39ce29c821a9ce31ad46f74e6f8d3239b650586371cd71de43994e69841a0bf224fc6ab093d399e0f786f90e8d39962e880f90881398e07f82c09cc300dc03f46e38dc61baa373c6e70f2d397e63a822f1a2938f638487231c7a08da72ec5c10cb1396e0ce81ab025531661138c589c7738ec5054e5981ea048272bc699141539560a284809ca714841d24e51834a02da727c60d08dd39360e9849d0985392e32984369c93379c2a84e47839a03940be4e458296189c2404e43837a39063518a0a9c7f07742a94e3d8cd60bf271dc6d10e71127e24f8e0c9c571a945054e1f80c202123bbc73b0eed38460ee84c68dbb1b8c36e4e0d83a6131a6f8c6e10e7137960bc84c69baf12740be4dcd83b2131a6dec1ab026136661b983528f4707642a947a180c61e7e035878e8ed3065c3b4479d839a38ea3cdc5730b1d1e6606885a904f101961c580648f2b116c6e6479389fe3792262c4af0989186630c8df08f1b078c715478786ba387a3bec4af1c211dd61ab8e0c8ec700c46eb475f8baa17fa3acc1e51b790dc61ab8370846f0d7411b42ad86b60ab211cc35d04710f3e1c183ce85530d6c15442f986b20be239ec3571b310db61ab836c86d70d5c1b5436986ae0da2206c3850819102e1c2840a88df12a4237473b8e7a1cea396c73d0e591c8639e8720832f1d8c0cb46e58ec61b92397c7630eb11b463b186d08dc31d8c37040058e5e001237cc72f0df11b3e39786ce8d7f1d7c35f475d8ebe1d72366c75f0d991d4e3af87528e1f1dd438747078eea1c1a2ccc7870b311d563c387548ef31e543c947258f2a1c9238bc7950e2d) (ReplayFast.packedGroup 6 0x8bc340867901ca2d2c2148bc90cbe18c40ac895296972d9c5e786810cf22f4c32d82990c5a266a58cc9351ed62b9c0728f6b15ce3d245e7822f0a063dcc58c852f1ee21b2436786cd0dfe1dc437b8b410aa2378c1798b4a9ee712c425a806b0a860f7a7b8c02d1e922f3c1178a19015e2a9a5a5c629069a0dcc5a5829304fa2f4c59c8f6f818a3db62cf82789ed7034c7b4c935035e06840954f5587822a9a49acf55095e24ac2288bbc926712bc25a8932812b0fe449640918122025425549339266114c49a4f6785fe0d2a7b2c4b309623d2a7b1c2ff06913d8624489289ebf0b141784f5d890e24c273ec0971cf9295625984b1149a121c52a4f559eaa09647ac4f5b9e92163a7acc4b311a212cc25a8f5707f629027abc4af0966293a7aac4af0966293c7aa84b3096a0fe45204f55896629427a9c6a306d539ae73586349ea312bc2598f4f08ae11745274f4f977a0f2454e4f4d818e105a55ac2891569280622d8a009e970e347014f49896212d4220c53707ad04862e680f50d3e0b6c1b887350dbe1d543c2812108820edc2fb4f478c4e052c1894e6d8d3218347364e538096394a7a2c6af0c0d182635486089e870b8c1614e51833239427a0c1dd1de11d4e36b875301ba116c2064f3f849a087279ec225121d3c4e02a8f128ec708bc3b14f3b8e4a0bea79cc225181d3cde145829d17dd377e37881ec8dab1b346ef43cf80aa14b41e746cb8daa1b2a79ac2791e6713ac10f4f318d5e17fc797c6850b1d3cb629c855e9e1714e42ad4f0389fa07b2774c54307b901d602a8074977314b42a6c5870a992de617f8278968314bc114890e8f2b145476546fd9b6e1af2284c06900d60c4a267c5e31dd102e605c84cb87720d3e1dd8bb884d71a7c1b682699e4217ca0fcc5090f2902e601a804106c20d8c1af8b2515722b540188289017602e41518b4103f22be4583826904d62e0c11381f10dee1b5c06f80dd029e043c1a78b87069a170c178434f806200d459280bb05122ae457c8b07044e07c42ca834e84d702ec1448abb170e1654796426986c20d7c2838503170e3c2c5c141f9964a2b54144803116a607e40f7850317062a3c58382231e0507e65928ad501760a2401886f70dae03745bc8115151502e601882890176010405c836315f22c1c54081ef0de21c44134820d131102e605c86f103de133c265826b0dfa07e205cc6fb0e2202e2796c0310a0e0d3c0f74f2b8d861cc2749c1bd1d250d3e1b0835f0dee1bd436b877301be0d3c2dd4f27817e3c9a794c6c50f013c9e2cb840e844301041b0836503ee07d437684ab0a5201441104f2586c20d7c4c5898d063a2512791c5370abd3c8639d878a9e3f1a7c2f9878b0e760dc253cc69f06e10d560a78348817307e4269826a80af12ac369403584be00d42848507153100d61aa8deb01722bf45728bad1e420a7405e8a79006a07bc78f80569e4311bc5e84f1f8dee1b5c06e811315453c76005801901013746008808080ff006403f4795806a37423c4c00b0032021202bc29d00ad11be1b0836315d90d5605c8b7e80af07bc2c980bd070a01041aa86f10dee1bd43a786d70ee610342078dd901ba16e42dd845b0b9a03d4306848b027206e434985f70f2a1e2401f872f032e12ac02b846e9e370a7454c4de18b2637826f5c36106c63af25b8c4dd09d6157a232c5eb0b7102e61dd825f06c20d8c05c8ebd15320a7456a40b995fa2dd41c28ab9008214541b0836306ca09cc75e82750172006456a859109d600c41108deb160e1bc43a786ef081e14bc2988465170639cc5b84a8f86c20d9429c8a8e9e3308bc0f64f1388ce0f42787cde70a993c2603b848b1b853c1e1b2835f04b9399e55c8225160d37ee297852d162e27cc5cf4dd38c62399a6e4c17301092e4e0298055160e27cc5b84b8d89c6157a5b6c21b1e0e0862540c4fd0a122dfa363c71d0d8d284e26c84e30ab50106540804114252d166e4811c959f13ac2e44abb8ca63c4a54cc36106c62e1c5768b249427284c5bf8aa31e120eb45c94a8f80be088250cc05300e9284e5098a1915152a2637686f903d9286678483ab151d284e78483b707862db24f9c36106ca04662a1806b044101065408f09008213dc287850d06ca0d8c26c820506c2136c008822109ba004c13d89f302322ee41db8b8c93e72ab45548a8f15462a14543852f0702144c113859505161bbc37881ea82333c2408c42ad8b723c3c6f5411982320ed41e58b9282332a3c1d98aa280832864540811900820ab2067ca27149e033c49342ad840e2a8c33d83630d120d7c3038a890bde0ab208cca9900832a040208118855b24bc4f98a1280833c240d683610d1a06c433d819f06c61a241b283ef0aa637b46e78395025637ec00380090016009410284e309ca08841ed827b157601041038607144e0ab45c64a27887236a4229845b12552836233896e93e70b3c1698a2e855b02bc1f088ce82331a245408f09035a11341b18a0d06be289c50c892702320b3c1038b4482331a245408f09035a113450c892713e6046408d868915023c240d6844d124e0d8433d8363055a294c2ff85bf04e928660d6819f1bda04aa4f9c68915023c240d6844d124e046408a811b0d122a0478481ad089a249c1b18a0d06c2286433d82ad14a617fc21589f304c22b3a156c3630d12))) (q (ReplayFast.packedGroup 6 0x1bc437b87450f022ddc5c486cf0b261bba156c00308520dfa0fdc033084e129a013c1fb004e2aaa0fdc03303f600cc2138b8509f61e02136cb951c622bfa0d9c0bf00060dfc0d9826d04562da2136c41d005e05dc214842717622f542c98033170a13f41128b1b0f021d0c3b98bd504da0dcc6cc83490c520bfc2dd828b167509b65a680330cf21a1c5ea86010bd60a4c4fd41b3817e01b4019868b036619e425781a1096a161c2c78a4714be0fec05b88d6805f109c01740bf86fe000c21380bf005e10a4115822504da00cc27e8781081a1d0c3b98033055a0f340bb86571b310f361df8b5e855b00cc27e841d0cf21a1c30082ad16b6119459f42ad82ee195c1a886d913f60a4c1458b0505fe2c72136c033084e13f420e8b7704562d540bb865708522e245bd85930bd20ab4149835306e62d0a05fc003017e0dfa017c02f004e2a3205fc41d085200b401984fd084e02fc7948b88817f00b401984fd1e5200b401984fd079a109c5b98b770d9e2c9c1c18055017e165c14585110de21c4425586ef04da14a429882f316121e3457b803f15190f362148427006613f401681ed0dea1dcc37b87451eca0f343c084fd17122ddc5a184658b260a4c23243cd840e0f34253cb7307862a521e6c4fd005a07b437b87450de21bec7b284b1096a0e0c3c08b8916ee1b3c5468af70b261bbc3ca853105422c2475e82ff16aa0a644ca83cd132110260e586a506e21d84253437f80da06cc0d784af034229fc570812b016e02bc4528f5908aa2352001c06d034206a4001837f15c605f457580330cf212bc3438ae10bfe17a439f8975091229821bfc003007a0dfc2048701084219e434385ff0e2612bc259873f1b522984072848912e91cfe2588a5a8e2712c45d4846714b51c0601e800306fe102421080330e0217a45d4846700da06cc0d084b1153a02dc05788d28e0312bc2588bc51766119c52b84b30962114c52646d98db217ac2f48b468db32f142f78b50881300cc5d286d9081217a45cd46d98cf21a1c2ff4409973612bc25c8a60872f10241cb84aa8d9f12cc25a85150a262bdc7188b6e86ff0dfc019839196f60f2c546437f8d0e000c33c85ff007a00cc7a8839106fd134e25984b515f638c45c7440d877e2f121c8c4fb09a614542898391085a00bc25984b1096a0e3470187810e861dcc2dc840d1c620a2c594440d85162bba1c8c4b3096a2c0c7188b9686ff00bc27d837f09620e445d28bc50f021cfc3a8840d0dde296c25784b3096a0f345378a6b091211544bc80e51265103625984b109aa16447898f4d17650e4601784fb0f021d0c3b9842d09f612cc258838d1c06031c20b85910b720a2c1df8b32807b00cc5db83cb1541000e0368033034206a40018ae315b605f402a803d15d2103436c841f15ae13ec01787810e7e1d1c367807702b20e4456946d995c601b40d081a902fa2b7423384af096225344df81591dd62b4c32989c08a2313f401681f0881b000c56d8ae300da06840d4817d007a2ba420686531d2a0d4a206c22b15a50e46329874f0ea20d441c88add08ce3c4c793853115a20bfc5664391883e2b5c1df8ae0807b015401984f90a5a00f456e841f15ae00bc3c0873f0e8e1d043a886cf0ede1b6201ec52d070600cc2338f130e9a1d2c3a887010e261cfc3b68f2707222b4456b850f007a2b3411784f91b8618a43188ad308170bfc1a8403d8b3e00cc27c86790d0e08a45a08dc305e618a43188ad304ea17241a682e10c0d000e019842b0846000c173805308162edc5d58b9d16fa0e1429884fb005e1e0439f87470dfe1d3c49a8f6f166a02fc2cb840d000a1bbc21d803d0a22381c5c8440b806610ac211800305ce2a9c2058b72954f14c42058b7708ce3c4c3a6874b0e021c4c7938b271ede24d61798f3c881713ec0178781044a102a362c0c504f10b9e58483bf1625000e211842b0cf212bc25986870962000c362893516f62ddc5b98b7d08ce14b45268a571e261154229874b1252296c389860705ce3c9c6d78b26926b00cc1bf8391045e102a36cc3d1045e015478446c5806619e425784b30d0e12c45d18bcb17822ec45c2846709f600bc5268a570f021154229873f1252296c3a7860705ce3c9c6d78b3a8007142c01989350856108c001806d034206a425881810d8a2ddc5b98b7d16aa119c0ac894c8d8b00b427e8781081700b40fdc4fd0d89000e01684fd096612d411586d916aa2d8c5af8b5b16b2119c3c0873f0df61d443a78f131e4e134426a8b23081e102c6d7800308760a845ab8e3103f62bca49ac6531e591b66329850b1e5914162cf8b7880672ef40198f55170100ce282803308562ef45738115154d14162828033095e12cc5de845b08c2293a282c033021e19e425784b30d0e2ef42ff8da8806724d40d781a100662d9c5d78b80806700cc5d0428d89b22e32019c935035e06840958ac7090a24d425784b1071e00cc072828d086b27dc4ad848913e90a365e9828b16723d94216403397022f4c25984b115ce10d40198505071a380c3a38b390db202ec14680dc975f10ac0954ba197923da42138b8116cf3d545de4ac797022b1c5d08421175e119c25784b1177a12e452b4b19896612c425a83d907ae00642758416958f12c425a8b191c022b1a5a5c4290cb52c6649a8f6b15ce3d2458c8b67179e) (q (ReplayFast.packedGroup 6 0x22a2458c8b1065e231253ac1b901ae29d23a1c7431195031e063842c97231e647b7842e971f32641db8c9e971b19fc33b8e5c971309845074b85891228a25c0c519074d2df62cf827696f702741f54b3b8b9a09a2023c04716752de6533848d12e52dde5bb83c9075e311a5bbcc530762362a5b9c1cb037e07144724b6f8fba033a51fca3f13d52da628c839e809b00540088007040236d40264b678cfe19dc2e0865a96c71c5c3994af795ee24aa5afc91d0372259a447cb5f111e226a5afc45d16bd223e228888e96bf115c4464b51818a2d425abca2d14560fe45124b5196a23bda5aac5c707c10db60de832f06da3a440ad4b5189e209da59dc68d0cfe1a2c33b8b3a969b017402d81b4968f00e403e4b45819a0c041394045808a0e8a5a1c53d04392cfe03381b49677147c1024b3982c2021259ac2790589129e00384a696570f0c5f149f5890e27d2594c53d04352c9e22b8938963b15244fe4b1b880222da1b6c1bd065e0db22c0c4e509d6160258cc2d513f5251e0cd844a928b251c4a2831d1315251e1978319128d2c562e48da284d30b6c77385b104d1104e209844a962700dc0754b0b8a7a11924a4c5330ab5134e2bd84d2855b0b54156481f867a2522156c1c301ae0cbc1564819871a0e2422347c78f8a1f1c27a4667903a207c27a45f9902e206427a45f58bf2199c2fa4b0983b21322582c0a903692c0e0df88aa916f0fcc45b4aff80c6087257dc3f314952bde2318a608dcf183409c86350dce0572375c7250dd529362e38a4c95e7126472a4aef968a17ca573c2ff04352b8e1fb89aa95c3042c1624ad781f210fa566c6770d0a17fa563c34304f11b3e0e786ce95870fd44d54abd83460b1236ec0f30fb5047606b81b90dba0472559c5cf05a617da555cead023926f622c89bc954f042c1614aa198ba36241d68d8c952b066c2a949bb9376270a50cc0cd15291b5601686d514311d2609c8eb11d850f4679b8bff05123072091c74907a1047e0918189023d28fe48f82d9147d2a760a58314952f173c6e589c0949b19fc33b8a4c952b0c0413c4a918d2616c42f947698b9e03cc3b448fb91f6114c47c49bb88c2116c4dd49c391fa270c22a89bc80ff00dc03f4a8380ba05940424a7f82f210da53ac11d031a056a537c179010529b66dd80ea94d712840414a5b876e0f0c6c04a4d8936196203fc17300fe03aa519c05f0101037e4db89a3063e269202bc05701bd289e0e7817a836713fc0d9412188ae0482506c29b1bc128060188b0a9383070477049bf83a63792032c36500c91c060668700932b00b478c460986c218224c8c4f9177125e61ae8b2a8e8b041c3a2494d80523c0a49ac0ff1e851df6195877c926706f472b473d8d4a1cf2487c4b11b6124360f381e511c70d2c46fc35302860c5246ec0391c3d11c623883dc8fbb178c75d478d892e1e323edc5cf0555124e2498ea48f1b10443c0c14508fd1dc6611829117e91db64868c47075230fa3b0c1a3033605f23a8c7510ec20fdc2018a6c8ec31d4446e83f511c51d4620083ff07e6237a3a6c04503691d2e3a588d507ee29123a5c40107e6233a3a3c74708020ffc46b474791aa100c52f474584020b0a3a1c3f714651d0614b828319791c4e0e7809b03691c4638987410e220ebc62147418e821c4e1de87128e831c4461e473f8e7e34f414e8cbe8e7f0a2c1448ce08e270f241d88d7e8e230eec1d48c488e0306a40d386d98b4609e2367c4b5013a06d2364c1c3023916e63ed87dd09e9165e2f38a27149e118449344fb84c20a7a269c57709e911de034847707b910ee02f821e87c319dc33f865887af1a9c2ff439783a20df21c0c4d3070206840d484b1096a0f5c20f859707c22b0c5d480030056034c212817d176e05542ce8a0d17363dcc1ec8f49162601445e0822900ee25bc4b583970d910f861eb841f09f60f842128baa87c3134c21d84d307ae13ec2128f57096612d4520868b0cf20f841fc8b9d1eb6294227dc4d30b2e0f5c25784b3034206a424284fb087610ac0be859d149e16de25984b1091229322cec4b312d913ee242859707ae107c0d081a9157e000c069817d01a605540d781a1025613ec54b45979e020f5e1eb84d28a9b12cc258859d082d14a62cf85c88a27017c11d821889f7045447344d389f6134a288c5c306a513ee1e584b3096a2a447188a82894f0044042446580be0872206c40d14022422206c45308c2241a1efc50d1b9d0f5e1d983ab16f50f365598f7315790dfe02f8084855b04746f8836c84db2e8c2338bb083f709642ac41b38c5616da017c5930b71000e0018033005e06cc0fd8ae904da0ab458c8bb084db12cc25a85150a2609b2156c4b1096a13f47b980bf06fe0ab429483d686ff3dcc05f802d09fa377a173c01901d50ab61c286ff0dde243c2cb859305e62cec7b78bd483f7000c01781b3006614bc7b980bf09fa153401684fd05cd06ce0018f73005e2b347b9802d017e2c6c01981fb162a06cc27e868b0cf2163c2c382ad099a0b9e3b886f91e310ab625784b10916123453a41fb80663dcc21382e6836700b427e84b1096a06cc37b86f30d9a1dbc03b805107be14a42a641b3805a13f478c40bf845e089458d402f9e92000a013c0c501d5000e001837f017e06cc0fd82ad084e009c296802f006613e420e8f190706) (ReplayFast.packedGroup 6 0x18c59f46cb85c218ce2ec860684cb140c13245f190be217401145a98fae1f5401145858b0a2c64497458585ae0b6c48245638a6e0f722a8c919140a0b2c4f344ab89de13842af43cf844631e21c2c385136e0c7c4d14385866a0c6c5104265805a08bc1e7426389b20e920f4c1e51c8102e635782e50c0d00d613184ab006a2e4c016826515aa02e45928a99053a0e1205cc04106c60a2405c81e91311099601a802d172612ac131804106c20d8c75e8b25017207a4404898904ca2dfc545803f0dfa1e520f4c26704c207d440281e881730d8c1b2898104c2260a01ac26306c20d7c55c803501722be45928b0705ea2bc45a944ab8b0a154405c438586c60d842d48b75070a010401a802d172602f45798a8a84c7098c05c858515aa0d844c582891e35098e2b1804106c20d8c1b28551130a20340fa85f1172600b475e898b164a098c25586f1150207b22f8c3610aa22ae401a8b250b322d4c141898a8b330d841af8af08aa30d841af85510b0a2d4c5788ab88ac70d841b1899d0b0a00d405c856316491616036822f1cce2bd45c1456386c60d844ce855116a60d7c4ea8349051605cc5c38ab9157608bc5c14551845a088c5c18af5160d14ae2818f0f13290aa64cf89a505a226d20c3c36106c609ca09dc52f0aa1037636580dc825b02bc36a40f780be00dc6e440db859a09842e7860f0d2616c438c87150f061e4427d8a910be218cc27c80f70e4e1df417d82f90276089c01881ed0dee1b5c23180da81ef16c4307869304c20b3438c87910c6618d424285cf0f0617c427c871509f62a440698ba3030e1dd438e82a90dba1f6c75c851501da065407b8bab0ac61614295845d174a16640968257127904b6174812c8b3300c448e8a3b10d228d47a486751c323b342038a390b32122c37786d301b53d262a3858e974b077c7898e9b123d061e1668261030d1c6638c8723174916fe2e285bf09e905261b2857d0d21051e0a48146889f113c1f742ed85da075c1be4f3b8a16163a769c38b0a163cea0a3c14700452a5e1698a96928f3bc42eb89469d633ac427a4de38d563b4a227c1ab089d0f3e1e78de28c3f187c31184f49e8715cc3c74dc38a0e18bc14c8dc29e7b02741f74f3b8a6e13d25ddc58b0d212a9624a83dc95372a6c5dd83c715492a6e1e283c915353ce6357858e9e6f1abc764425b8cae05e4537855d04b60d4a794c52f1c913c9e030803701013c8603080809e33016c030878e84271ad43cd40598dfe0164109813b09551bee37d8eca8f4315cc3d087069e2f0d8c2ec8690952f118c54b4ab388c62aca774c06b1dd13c260258f089e2707642614d9f8bae1802686c00d00360202685cd9f040930166858d0d076e3012784c52107453b1e1838ec68b4b168c13a45a18b4a16843484eeb8a1a0e52773c1bb067e01c40af4ee18c3a0c52505c33514153b7635281cb06e21cd43c285cd0a4e17da74fc5d50ba613d24e0c1c7059e3a7c4e04ed389361302764c5d70bfd1d7e35385c30ebe2b341eb858f0ba638ca761c7351be93aee0e08ec888d71a9c32c443f8ada0d7425487350e721cc43aa89790eca11ac21f4b49969227ea513c1cf144e195c0be4eb180360f72756c5bd07ad3a560be806d01713a4635884c09d1314743484e5f8d62131a720c1e3048d38ee0e38a0a9a97071c71d80b0949b03940bf474983760cfc0388748830f06240c38a4c97471cd4398871d0e462e8c15547258cfe19cc2c7470b9bba1e646ea42fd840e0b120c7c5c307ad062e18d820d0d46159c17e82370316063c74442fd8e161c24392873105fa061c7204381870200ca623c1d91de12bce01f81e99e2e07a21d4cc471a960ea46a74a0d89fe2832209c5db08251b7616986dc898b076426249958a062652553c61b15e5270e2f18aa693770d1476940cb8712032a21ec4a908791d4e05e875291f7270c4dd88fa97ef38dc5fb4e5d935626c41fc89b29c6f08b471b4e57928a26926c5cd8b194938de117822718e5368671b8da107e6291a71bcda114bd387e0d1847e9aff30a41dc83c71841354e6bf8d529c0f07740994e03844e33ea6f8cc87044a33f25ecc22f17b1354e68a8225194130a661483c91aa537960ea80b69bc32f841d58be68243070c0904ddf991608946814dcb89fa365a6e1c5930b7536c643b8da987fe21f25bdc5771bee2dea5e0cbc1180a0eec6064bc187922f025ecc22717b1362e1128d189b033ce45f44d7f844e397a6b3cd8f07923152687cd0f0446359a6a4c2231add33d61178e489933089c6004bb1844e33d25afcbb116bd323616d892a989325cc1fa896a988f0eec1d78d4896e726d423088f696bf2dcc5af4c3d845e32325fbcc8f044a341a5cec69f173a0dc25fac6771c7d2f561938a1497a7003400d8084979f1a8c1b84bcb875a326a5e4c1e304112f061de8d0c977b28ac1ff8a2c8b131a8c2c446d5844a1b525dcccd907922fda5dbcc9f07922f8a5d9c19b035602da5d8cb73038606f44754baf9dba2992526ca4d0fb52eae1ac85cf059a09843b587210e5a2e963ed8ba3831a0bea5d0c4950cb123061f988c0973b3c842fa4b979e422a425cac463138123362318b94917b233419e88bc972b013c08f4a4d9e761c6a462c49b149a2e3461b48b1998a0a2468e40478d1a1a2c0238e37040922a64588331066e)))) (q (q (ReplayFast.packedGroup 6 0x1b8e2a08464802f050c0ec83130b4e005a010c45500411b2634c8e6b06d506fe0df81bd0376232a355c1e703ca189c18a45f9837a06ec3d945b9891a18da2d4c6af0bfd159664c8c2e89f71abc30044f197b23602276c67f0cb9139e1e18d1089bf022c3718ee6899f0d041cb421d843a0c4a256c34304b910e62e782d10be50e3633e865c87171a6c2938a968713070c5e743878d563842127ccad051632da0ecc3411301008607a86c8802f19cc13b82dd072d003e3b68021070e003c1c6801703b2261421780d301d6005c0ec8863131607644c2886307120e34267801709e200841c38277085a26ec2d5824f058e2624480424f89be0e241c681d90892066c00b88190cea131c4c28685071606ac1f884390cfa11ec07685cb10c6133c25687e5109222544fd8859038a04f413082ab0e3e1c6c4bc8717104e13ec18c824e895b137c1c4838d03b211240cd8017103219d426389850d0a0e2c0d583f1087212b433e847b01da172c26784610d3a1f3c3ef87cd0fa60d6c30a82610fb61c6c38e87170ece13ec2b68319049e1f2226fc389071a0764224819b002e206433a84c701da261443184cf09e2008426f84ed070e139c00787e111362114169842d085e16ac0698daf0aca227407588351376214c13087db0e361c5c27d83210bf1159600b838d070e0764431842d09e2137c31485c883b3005c2b289b703b2260c43d41d98aca223c1c68017070e10b427884df03b2397c73b85c88acb005c2d48565111a16e424f8e0d131516e600b886a8acb005c43580170b72159424f898a8b73005c706887a8b5313c426f84ed09ce114422f85b88acb1f8422d889a8873221c44287d8803b0bbc0974017802e159421c89c6802f159400b8457188e220200bc021002e007400784590b5115964398863130a15943fb8021002e007400789d50b5115961c4881907160e3422481a30cfa120c0a789db094626140108017003a003c2d4884103720e2440c868507160e3422481ab07e2068c33e848306b6066c33a8863110221d44388883095204e4349860d099238fc43f87b90aca02343b449db893626140108017003a003c2d4886313ab21ec2308880887b0d5c21e87391265271e43d89b788a221ca3fbc49d0fed21061c4838d099e21024d1ccff044a32220aec1bd0272057231ac60d0d3218d24cfc5d9057d26060a1830c90bf00b402a8e78904b0a6414b8cdc8edb0e1c1c4876c8f6b05cc03e40b98bb202e22b2c5670aca20944c08870849f1ed4127885e91170bd4176488588c21154445886311092676079835b0dc63b124cdc2891a75262e27884df070e0e342e4842c931307441a38e208f6b09243da486b80420e1c007838d01d610ba431c5d710311ed612687b51302218c1fe886a930b0e241c681010891260e0ec8e5e898b1aac26249818afe0e241c580a707e1257e2b983e892af0a64176490988c61174484493d8c860a32299c5330a6a1a4248fcb4d1609244e66e828b197920ee149828f1ae1203631e8641086d20260ba8ea2900b2dcc4d846c789b62b3a360c6c10d8e0b3c16589ea8faf041423746d78d0a19dc30346cb8d661b2a363c90b0592247a360c9db12260b5450446838a820c42317c6750589152e04e809907b511d62b98b8088df175c225439b8bc62b82114cd61045232221aac521040e3774102434f8a7e11d41ee432b80d6150c10e42f585160a6414e8cba85db0bb414482971a5d0bb666a828319850a6e07986c70db90a1e18e8e42850b15cc1cd83ee84431acc1764073859e3a2a029c287177e08845ae805315822be458882270a060d841af828502e62b7c01888090695014e1af836506562c44029802d050e2efc11782f5069e1bdc366807301560d841108b5d0536140c379876f04ba160c402854a869f0a1c4ca8bbe86570a1c5df822f005a140c14d82f504422d741b0836506be04645cc834b00aa18a4741428784422d7455d8bc3050e20344c742f584422d741b0835f06a90a6e1b083650a5e14b4588811917310a1e1b083630fad0a161af836104420d245ae4221869e00d40cf81a7062e0a1c56f822105360a140ab842517690a6e212817e850b0a141b0835f12ae256418d8f24850b08841438adf050a11bc5984221850e2b7c1b0836306ca2f0c14d80310a0e1a0c0f786f10dea1be43b9832b177e18b450689e51076277c4e38ba715fa2cc405d859505ea0882195c28715be2f0c14d80310a0e1a0c49e81ef0dee1b5c1a7803506c20d7c5478b110446266c3178bb508322e9c6ec833706562782341c28715be2f0c14d8317069e00d4341867b0c5219743608419174d24f61438adf062e0d840cf81a706be3c545604287869e00d4213836106c63af4598893d17860a1c18b86830cf6067c0d3835f176a197431789e513de0bd418e8b1112be2be40c0493d869e10ac01a422184422c42360c5930d8121a612c8f1c8d83141c01886c0901b2bd4588834f006a08941ef8ac0901318a479481ec900b18a41a547d7853a0a2c56f8ebd16611e561308d1c8f2312cc73f47838b4609ea238c43708e210ca1f6c06117ea0fb23bec1cf02fd0256495809512491dd60cf81ad02551c6634c813909163a4a38ac31d1c8604dc76846fd8c3a383a114c22919fd036e19280da8ddf0514553849902fe3c9c0c046d38432) (q (ReplayFast.packedGroup 6 0x121470882f7091a0a8a0fdc1e703ca0c340a181fb00da07d40c8815b0d3204d4187860b0c7608d474982a504b21a8a152c6991cde18dc0e581c30f2e1fec3e1873b188e0dac16887fe83f707ec0fac0590322056c34c81e703ca0c340cc830f0ce6182c0a1863b046a006c006807d03ea38dc39987790c6e121426382a505ef1fe424387fa854b18dc2dc82a3891622420c8c1e703ca0c3409a814303b218ec11a815b00b206440f4835d0036078c0068865107e1fc4254848b05461ecc03e85f900e2137c63682a518fd0a8e0fd81e703ca0c340a18bd283f708d402c84e109de07940fd8bf6846b056c02c819103ce079419a833f0fa626043f8415b80b206440f381e510da056c18d833310b62604400415b80b207a427981e709c2079441c815b10b6083467782610516212c68482f50b91056e41c82a3058e19c43e08059032221b40f384e109de07941868143026a20040de83690e721b9411a8cef04b20a242ac815b00da2fda11ac2a3058e064443681e903ce07941868143100206f41b487310e7218ec44b84a903b2212c09a830f0c1619c43e0835d046a0bbc451869f0b9e1d942b38259114108d60c8886d100206f441c81e906ba007c0f1800d0fce03ac07980d7032e08d465542a380b207a40c8886d03ce0794151820d10b618ec18681d90286225c09a884b100212a40de883905920bdc39c83688547064443681e703c607946718cef19e60a8c42582f517f2228c16d87e68ce307a402c819103ca21b4338885b0636083434b884b05ea079c67784f309c2172441c828b1a111a5e0f4805903220794436867110b60c6c10681e70f9e33ba338c19110da071c0f4808b015601641ae81e70036078c0f2800d0c760c340ec8143112e04d4425807d100212a4199807118da31fc15182a51e560da2307c83d05ea215a17bc1e906ba079c0f181e5059234746748cf3054a08d40cb42ed854e065a0fac6991c7624cc3d4405990060644407882105da07d43f4805912661ccc3bc81e703c6368c17b85ab133e1d9c40388150d2e18ec405405992661ccc3bc87310e4613cc0f384e109de13a40f2880300b2202c31d830f102a19f4305867309161d9c4f685ab0bfe199a0fac19110420bb440786990ce2202c38682c706d61cc4391880300b3183c34c87a703ce078c02c880707360bd41718813103a1f1422d8b3a80b307a40f381e303ca09846778ce71a5a0bec60a820f03ea253401480590de11c36338880b03222084176880f03ce078c40182f70d2e267c403469785921e52338c1e703ca2602176c80f03ce07941768337061a050c3f442f789e6079c2708b1485eb079c0f182e5133d0bb63ec880e85c30734526422183ce078c17041d983ce078c0f2830f061a19f455e419184aa064206dc803103a036c405419183d2079c27084ef03ca1f6c386819104ae211c11081d9107a156440385490652083468342218e1a06443ed82570fda138400d84ef03ca00342ac807d100e0cfc5fb41918322095c11082ed106d08860c8825709e6079c00f84e1003613bc0f2800d1b4617243598221072e0df40758199061a156403e877717ee22c416587c485db384c3d684051065064638681e906ba0ba417587bd0ace1a5417687ad13f61f2c04585cf03820bd43b4882b0c1e1efc0c886710ed61c3c390869705ee1b723dfc1e90ace022c0e0876910563abc401476983d20d740f381e50c760c3c186876910610bd638682f50fd60cfc40142f583ce079417a42ed85d20bac27084f30b92079c00f81e5001a0bb44ab80eb05eb07643bb42ed8e1a0ba417584e109e617243de858303ce13bc0f282ed03b20bd406d85b10ab2202c2a48d7a85eb07a40f381e510ae0984677820d10390bb60f3801f001a03ac17a82ec8f7b1f7c12b87bd0f7d1f7e12b88368f7b07a404581e703ca095c3f1889f0382036c42a863b03b20c3444987fd026a12a4245833d13391c363ed87c110961ef4174870d04ae22823dec7bd09e6079c27085c91b4620e23edc1e703c60b7415f82bd0cea066c1be470d8fce07043de88a303d2022c3ed885b0e1a20823edc69b03d2159c1ae81e703ca18ec187830d112e1da6305813509521da2386c7e70f7a228c0f4820d0d2e1c3438e86dd0f9f098441c47bd83ce007c0f181e5001a0bac3598221072e0df44cf87e71072200407581991096035c18682cb0eee3312170c2e1133d0c8e3de832310160ce43f7432386420c8c3f447bd900620ac19387ea8eef1ddc401882b065220e23bbc777064a0cec405477790420c8442d46ab8b8618122bac1e30d5507a6411857504961ddc0f483fb049a1efa0f4c1e9049a22222bac5751046093444c824b0eed1eee77083488eef15d441181e90f9e1ef41fc87ba8b1316243bb8f528fb30c7c40546a38d461ff4450871911251a8e35187d91002225c09c8e928fb315243f4871910290c763ec87e9063a202a3ecc31b06661fba3e9c80f10da0ca442645759046092c3db882303c607943e7887d0aea091c0ce84c88f9f208c0f483fd87fa21ba0f4c0a70afe07a23e6c615027a1f260e0869b0ed11ee612c855a8edb35d41458d2a8ecf122c31a46ab85de0822332c1e7051632e2176c1e705d918ee0a586aa83a7074c6eb46398c76199431c471f975e298238dc5c30cfa0f5a38bc311061a) (ReplayFast.packedGroup 6 0xd0c25487e9104206ec09c86950c1a3ad46cf88128b670b1c00f81e90466016412e83790b66133c42b85750fa116ce00d800d05ef01f4134c29307fa088411283fd03ce09f464040db858e007c3db83fd03d208cc02c84e1003613bc006860f0526097406d82f706820d0c134807d0ab232a2134c1e904660164038825d06821fb200fc01f058e2f22110c1e703ca09f467840db83ce078c4038bf90f89007e0f4823300b21ea43d783fd03ce138427787ab003e16c42d9829d0cca03b42ad80da81db016400d800d0f69036e1458d2518fa3ca44ca401f87fa1ebc3db81e90466079c6938289199a09740f3801f03c6003406d80eb17f2016418b881b100e1fa434d82610376202c3d282690686208206dc5e700b2079c0f1834701b620841cd8bf9057a1f1440982210d2603b40e0845b15dd1ebe1fe81e9046601640f3801b03ca003412e83730f5e349c4d1828900fa05cc66647af83d20164119825d06e61eb61fe87ab00b2079c00d800d044a0a2c14e8c7d0f6a19923d5c1e703ca33b41458cfe8d93183424586c881b701641a3834101b504a60e68e4701ca04a23cac79510351ea61b9825c87fb0ff40f4823304ba38143d443fd87fa005402c86af0f36194c25543fd802a016427981e709c2079470a85c90c920ff43cd87a990ee1edc202887c87fb195424f8e7703be06643dd415b87ba1e3a00ac7a907fa21f400a825702b517c60f38059198609f41b98ccc802b006c00f8015001a38142f847a987fa21f43d587b71ce21ea23d5c7b703ca079c1b3805906a60d2477081991cee1ea643783fb10ed0ff61fe87b68f4b202c31d88148f2f095c1a4422189e6138427784e90b9a17443338221100d036e41080db100d1e5610688548eef069c0cf8e948ed31034095474d80921d323a4c48b0e911d9e0f983810a3d12660e886ad068e051448784991d011d7e05280228e4307340d1817b00f201ec2064719892e05141704715888e1f742ed82768e1b017459c46018d0a19dc30045198a323a222dfc2d7172e3c12007c00f0b7d1bbe0078eb08c3f003c30f4147801e051a374c00f1d1d1b9e0078e8c8d7f003c74f46a3801e1d7a34bc00f11890136007804c89a7003c2694671801e3bfa309c00f1ded17e60078ece8b73003c4eb451b801e38ca27ac00f186d137e0078dfc89af003c4d744cd801e36d2206c00f1b65042600781088047003c0114355801e13d2191c40d13f50c7631584cc85ef016441e88470686152442542d180960d52152c61b17410a8e4868058850b0294142429b8ba63ab2143c05f1d8d028e007823303d2028a134c48b0dcd099e5bd8f3c8323079c5a840938d3209a2023c51b008d023e1698b9480b3023c02c82590f6d023e0f48093102208340f281910156343463980af180501660478059093e36c20c8c1e703ca0164716881103220c6c427419190ba09540c8423590ee0fe443741f5813a1e3a0c8c19103ea0c6418d880283eb07d442e419183ce079402c8e2d03ea064442641f584ae079c0f280591c5a213c047805903f607444c486ef03ea0c840f4835d09e6138427784e905d60ba416e87ab1036205433387c7100e022c2b384a90f9907d6047805903f60744377898903d20d743d688371062022c2b384a9027a185417582e905ba27ec3e587c910510646415832d1015023e04787f28317007c00684c501d5023e04787b7102201645e9818b03ce079471684e109de099c426831d0f722fda0c5c36704aa023c0f381e500b238b40f4801b001a1eac3d8807d0321023e04781e906ba13cc0f384e1003613bc274800d0156022c0dd818b03ea0d9c7098235026e01f414387db05d60ba440388030cce1f1c1308b2105350a1e0c881e8846b023c0fa8e13031602ac0f381e500b238b400f801b001a01f4405807118fe0ba4075882b0512319a0fac1e703ca0164716884f03ea2044055801b001a01f40dd81e9011607940388e371da907d605581e703ca0164716884d03d2006c006807d101e064610681f48317079c0f280591c5a0c8a047c811011e07a4106809383ce079402c8e2d109d023e047818b04aa095c3d58817080a206a047c18b102e06440c581e703ca016471681e90546096440787a70fd2206c18e87150ace0a1c30986110e621c2411b8093011e08d2151c1e703ca016471681e9101e1fa43d5831d026e022c4e88e3d0e6107ee0f4823304b906460c581e703ca0164716880a8317079c0f280591c5a062c42881fb109a064412c83ff10a907ee0f381e500b238b412a87b1080a095c42a418b831607ec5e9826783ca0c9c12c84e109de156c5fb418b83f6079c0f280591c5a1fec19181e503d209643fe81e319c6159c3d282550fe2300c4e8818b007e1cc43098611046a1c240478236846b07940f38cef03c6338c6828c030a2a13f401486e909ae1afc6db82671d9507ee00d800d00fa06443f981f583ce07941938cef18e601c43d987db0f5e09843d64191801a006c03e81e703ca0164716831d18e61fcc03887b682b7219c3d983fb10c101660f480590322083411a81e509562fdc683815b1a1906460c8884e82b701640ad854903b3096443e4191846a056c02c81e703ca18ec18681d9028606440fa88430fda06f42458719045e39b20fac1f503ce07941878673061a050c31d815b03f6))) (q (ReplayFast.packedGroup 6 0x121432e80d9012224ac18b84b3149e129434380970326062407c8a0f023a0d1c1a28a2b14360da430a873105c63aaa08ec4af012612cc527809701f2283c3408679090a1974048892b05f2155c2aa8877035e1a1c12b824d05c624d43a2820306920b041388354812f12bc04984b114ae1a0433c84850cba036418b82f9023a25c412b8a2b037a025a08ec4af012612c452b86810cf2121432e80d9062e0be41a38a2b012e071c12c88d481b304e409e8971068a286a06ac2571455025e1ab84af096a291425283690e7225e40cb8221139902463408679090a197418b8629095e12c40498a5710f212d452289b10966293c17c84a501ea062c08e8971068e0d145158a1b06ae070c16a8615027a025c4e6825301b20354140825f091e37cc3ad872b0122065a129c4af0962295c09e81c306ae12cc52780f5096a29142528aab0443023412988d4823b12cc2578093149e03d42588a5701ae04e4001835d0239062e08784b3095e1a1c2d480ce812712c404982f904420bd40c583fd057a0aac1fd825705ed025e1ac80970dd639a21fdc1c501ea115425886a505aa0ab44a5896f0fe60cb41fd873d115a1a8c4ba82530b9a10fc4aa42f7970a259215ecf6111cd024e1fe82f90962024c24382f7057a12c416a82570951121e04982c707fa262424385858b0a28bc48c82d913cd121e04982c70cf21a1c77c4093896a024c2d7848715f516be25884b50b65165e21184699736119c5d4409381261a1c0c740938f3e0be412b84b307fa12bc2cb869d05f212c425a85b70b5e295417b84a9057a173407a81c5065a024c39e8a5d149610fc12684688b6f12d44d583fb0b6b096445a45af896212d42d785b387e6290a2d7c24d090a1a0433c81a10b5e16cc48c8e2b122e287c1a28cf70e6e197a2d9c4b3095e165c25a82591eb216cc51283fb118d16ce07a85cd038a1a746fa8401087e233a2d7c4b513920fec12c88ba8b3b236c24388d288d3274c24389ca87fb11a41fe82f90b3a08842b6824d12a911a6234859d835e1e722bac2590e9512a65148487146111a61fe82f905ea12a44ba846904ae259416b82aa88d30ff417c894b08d212ae12b896488d311a419682aa88d30d5c2ce82f5095225d42e6869d08a612c44b7868b0cf2129425a873d0e62163c3b2844108d22e6a254c6870b8616a21fec2f9029e122411084b107f60964469435d8cf212bc34382c705b23be453042fb85162cca17cc4af096a368217bcf5d12510bd625784b1057f0afc5318a57091625c215fc2bf12ee121c4b742ed845e2ba215fc489091a297215ec4af0962007e00f89fc810f12bc258834905560a2459782ff161e089c04389b0855712bc2588434852b0a04575828b15a109a613489f685030a741448b3c84d327e41fc89f0845313ac26e855a844312bc25884b514862914244896a841f12bc2588a5712e2119c0ab8b5a83f725c44b583f912e507de286855a8377001c6e8418b8b6e16720adc5d115ad04de2c68bba820b32a41128d1a81db05bc6e040db814202942fc407f8e2a0414224401f93ea27da00ac82d1022007c06d807f002a15cc02c84e109de03b41a2855f0b1d03b60f480ed041a213a076c01f01b603b41fe8d0d03ce0794637828b18f5036e35b80da81db007c12b801f002a1e6c3db807f07fa12ac24f885d10ee01641a281e901160c5c0f289d10e621c243918811109e083411b866b05f20a2c0578c1081b719cc35482a280ff016400f825706a60d24277801b002a18ec0f281e71dc206942b9815a80fb32241458c7c803f01fc1fe805903d2007c03e81fb06e61eac40d81bb041a0d0c42a407d803e01fc1fe81e90466097402c81e906f20dcc26787950f55007e00f807f07fa01640f381fb06f20dcc03e84cf068e036c6938229051203b42f840db80fe036c076829d0cc9036e27084ef0ab20ff403f87ab003e07a40f381e30f5a201c40587a71042098410785af0b6a31f46728d2503ee3bbc4ca407d80b20dcc0f48567003e01fc3db83fd0036003403e822103760d0c11480db0f5a202a06dc7ab03d2079c0f1820d041e062c40387a70fd20724130813718fa339406d802d0a0e07dc3088a888453079c0f28d271346201c130880a8377006c006807d07fa01fc3d5805909c213bc2ac835105e606ec6b08c89168238244ca41bb80b20d44179801f00fe1eb40dd88068443006c006807d00b20dcc00f807f07fa138427781e50d421a540c582210ab220843d682288443006c006807d07fa01640f2834310161eb44d1418b8f5601640f481e705e608341a88807102e09840c58d27032b0a7465c40db83d2022c02c831706ba0bec393872b0e521cb438e870f0f0e036c0ca866f0555036e176876a803f0a8403f801f07fa07a4119805909e6079c27084ef03c613a40f2825d05ea0dcc33387ab057e0af4106867d03460c54307407f803e13cc0f384e109de078c27482c700fe267c3338d0d04d101fe00f80590036003406d82cb05aa20fc403807f0c1e0d0417b407f81b60b2c403810f07fa01640f481e703ca0834134822100fe0a0414a8cac81b7007c1fe80db0b6615d40f484a90f8916ce0f484f309c213bc274866709530834149822081b7036c16385b30377007c0f487b701160ff402c835d0466097440e881b10161e941bc85670682) (q (ReplayFast.packedGroup 6 0x8ac64346eb845a08bc641446188c227da374c22f17c50e166f8822f044e31c2194c385142a0ca451846e784061b6219dc32d06720cec4b446d98aaa155c26b86668da7190c29a855e8d7307cc0208205127a121a08bc11702362fb2351c1ab0f1d1a8617f827509d610ea304c609027a0acc18a469b8d3617da1f8c06107e117c601b870c827b0d84065813d0be116a62d482708d3b1afc2ff451b8d52146c065469180f21ba2343c5410d0d1a3e3138a9c8d17094c04245db8ade17422d7c0110b5d0a560b28253052a001c040451b85da0e942ed851a8d0f0c1c10d468189b2083a33cc003074919be0e7817c8cd719f418182c48c8b052c10745e78c8a179a333c40d0195199635c87a28c1f183c6f083c31795189600385dc8c330bfc6ee45bb8b76332a30bcc551b0a0f0c6c746158d4e07aa308c7891625183e6498c97076e2f7a03fc18500fd025e4f480971239182629a85f18c420d522f7c7910bbe0d522f6cb8f17c5146628c8bfd022e31522f3c64f0195177617683a2881b17842ee8354860b08cc0f48365042a0c14206806a8afb31741138c0c84f713ac13d4579846607a42be85790ba3003c566453f8a7e032a2ddc2891a4916de2fd85fd019516ce1e583b317c114e629c83548b5f006408644af8cae0d4a0d0c1a102da058c25745a9860a01aa2d2c6430c9a032a2d1c33f124514ce29985a31af217b46b645a38bd617bc6b845a1839a05ea2cbcaa114b631141d58c4a89cf30142cb84e7180d165e1d583ad1819153e2af861706a915362a7854d1871153e2a683b11ad115361d783c91865152e64f8b2b1929150e6658c2f022a3552299cd471a8617a469f451f80be1c5c10c45198236044c66d44d59812044c65841a983e601040d482b905020d5225ac1f3008201ac266820e89671a9c32d43f38e860fcc46444b1833a05fa0b8c17102ce01aa257c10d00d512a66a3829d1989129601c808081731abc70e80b9090f052c10244699e8a181428586be8883031401143fd816a02cc03543fb87fa0fea21fc90913f50ff658d83f713710fee45b88b8863b379c18e41238a5a048a1edc8c111850f6614e8d70879b06a413b43918c3e120206ec7991c8a3d2a03ac02b01ba01d21c7c22d070308ac650436d92260a741448d3886bb0a241488d1e80d301a41ee419b898613040cd8efc86b30d8c07f806a861f237c1874347839e062a190c0a3048d0c4611d832a85f706946ff8d650aee0fba17ccb6b05162c7a17bc10901d21d8217ac3db07b214fc23f42ab80d61b9c155400380061d32176c0030a3104de0018136857b000c2d242ab800629b214ac003123d0a06001853284e3000c369426d80061e0a0a4c0030291098600186d884a7000c5a6422180061682107c0031a1507ae0018f16836b000c38941af800618220d4c0030b4506860018ed88317000c7724189800618620a5c0030a3d04f600186248277000c6e2411d800636ea065c0030d2101ae00181b4807b000c657832b0a8601ac0f280391bee2374519854f0a963bec0a581cf01963b6a019c2db1db9000e7a783c7023a16ac001803d035e19e425784b303421a1c0198a8d084e04ac2ff80ce80670e3c019411d800600f45578425006503e622989fa806700cc1df839081b3006410f40d5800e3ada05fc2270275025e1658a0681270a6411681eb0dea1bcc3b9876f0b76135470540918396114c2e685be800712bc049800313ed021e1678a0e800712c425980871e96000c257809314ae26c417c84b5012238041368227045a02fc2338b59012e2c3205fc4b109663d2c5ad8b0f012f0bfc02f824d0431021e00186790d0212140438659012e0bd2043c2f9090a06840d48087017e108c2a6886902f902fe00184af0962024c52b89b101aa024604880d91ee602fa06cc22f04d903560438003095e12c40498a57136212d4700826d045a03542338b5b165e05cc1448adc81ab2d64596817305122b6a048cac9157e089c23383cc810f12bc04982f50b86298434080030cf2121432f82f9035202440438f73062a1e5a048c093095e25c400189b1084615343c4809102aa0bb2048cab51561021e17c8257095e12c40498a57000609b44d8822f12e204e43408679090a0bd432f8a2b05ae1a7c1b68289010e119c596400381260be4048850b0006035408e84af01f20364507411d8d0206a44dd8f2d062903e60d78687058a07cc1c040d9895e26c450d832104c22c8c3298257069503560018091095e024c43b89b105f21a3c34081af0cf206a434382f512e21704329851b06722c8c188876714360b145c44003812212bc04989b105f21a040d480d501a63dbc6d7824d01b20bd44b886530672000c1898737156d036617c84b1096a1104257809314ae12cc2cb80e50172033a06ac4b109663d2c06a8091096212d422084af012626c417a89710ca60ce4569820f16b10356048859f096212d422084af012612140d081a902fe385406a892b095e12c40498a5709663d2c527845908d1035633c868705de181a048c4b1090a12cc04882f5012e3d2c06a80e50861025e257809305f2025c14a818b01ca24aa06ac2f9012612bc495818b096212d42208a5709663d2c234409785f62f12048c4af01260be404880d5058e12bc34382d709f62982048c4af012612c452b86810cf2) (ReplayFast.packedGroup 6 0xa3c1498cd4904b032413943d9904a0f62415c86f0f750c664158318836306c4346878e90df0f141e38c3887b30f64667486d8f1e0fac2bd83a48893266c66f44478f8e2d1432243d18e7e0f241e8419b888e10640cd4447888e112433a8a9481b7036c1f7486b85e23754067475d9e12198c431448f8eba123a434c2b30606032a433c5f907dd21961b082728d772bdc22e845f125d0dd61ba86ba87570eac60c40c7885a031c20b484982d62122258c2730b4e0c4a063c0c7086d0bee1f782fb0961218e7298dd5169d21860d2819d02f51c9e192872690bf118c22b88a68fa71f4c22f845111d11d7e6d78185085d17e6050875e8bbf2ecc0ea80b70bf204aa276c67709d909b6064826c871b19d41c643318732177a192c3c707720f14621431f899a0b1218cc31f064a0cc418c8a2290bb19d442e431f863e27a242ec67d0d0a17ba42dc91504ee03ec0954859830633dc362476d8eda0a641418d3a8ed71dac14c82831a711dae6b8828b1a51132e33e86850d1217ba01ac4cb006901a629b80688a831dac13b42cd85da0d52165c2cd05960b644d0430b931e26d416c88f681b3150418580d904d911de23b8f4286370c6c5ea896490af298422b8a4e90ab2154554472d84a639822d1c5a30e5a23922d1c3330b45152e2a5885717ce0efc5ef485787820f2c64b485590ae2a1240ec01301520322273c597044e139a19ec85508020cf23dcc259002a1ee2052c78f103a02941d2472d866a23ba394c72d0e51215e297884087e3016c1f842cd91e623f416688f090ab22a445e88aa90a7380c6ae48519362100445a484d8c3a0d22425ca2b191a2982194c32901bd212607181610006008a20ac4150f0104f612c8015027a19f4771475b97623532391c723045a1d6a423c5d70f99211632b8e4a908724e449f8453128517062e085c706a921062818f0f03e120fe618829d17e120f6149827d18390c76281831d03d920ee6f78082907310940ef4827819209da410c83b104d1ade0eb86b706f9091e0ce8dbc842f085c123474982e6020a2bfc7070f45029e2bf80a68e4f1c9c62983bb187d1c9e1e483bd1b051c36393822d044e340a053c0a7048d179606582ed0bc91bae375870d104109161bc83770d0e2db4594824501960aec2d4445b94ee116c53846958a921a543a4483782e6184241ac05f047f08fc5a1483189a607d2415c45108be241a414cc2b0c5630ba413cd3f0532355a411c0c904f10e5e35983969043320c1178d44903f03741958f46903b134c1f4431f93c60c7c501424f849e0a2414e8cf09037290452489250242289240cc22b1949205664f822f1b1d0e3e61e8d76864b285c1928a3c87030e04117838e879f38dc1e74307860e0d2a23ac4750b1d0cee19d89e712b60cdc4fe481385620c04035480f8cee091a405c6470c7a199a239cee90cc510ce21b84730865201e344867b0bfd200e0b7816500d51f6626c8e388b0309e42c08260819303243ec48018fca15723ffcd5f0516348a319c6b10c651ff62ec85fe8cdf0514337453d8a7a003a337c4970cdd1fee3fd89bd11f91fee22b846311f11fe666482891a451fde5be859f0ed70334064876b04e911ce23984168a7714ec1ee453f925a294422d8a6488e311c421984eb07a6105a29dc53b0a7d174629d857b0ba1047e06b811e8fe30b6c58c453d8a8214f42db47df914a24b4202892a8bfb17f43ef47ef8aba1a9c3f285fe8fdb1a9c32e466786c6199a3e8cc9d02a6335a3e6c7cd0fa224aa3f5c67d0ce617fa3e4c6a70f911fa60cf817a8fcf053c56547e58a16191c140855a8fc726cc45a840513611f863f08297050632fa3f0cd2d0512334a3efc5fb0502003a01ec9f300791f6e58e898e8f7b0c6c4a2433b86761ef23dfc5370f7d02fe28180be88731a7c21c472180b21c823e3c5a70f8d052e0f9814a887b122c21e452b8706217a00bc341002d120e117852a8067116c019441d852e0a646664391886610dc24b8416867b0e4419e8331066e257219ec9e9067a259a1c8c97d147a0cbc5014097890610741c84087812e021c49547d9819a01aa3a0c741199e0a2469447d391d611644bd47d188b2293a3e7c1c512311f36228845f124d1b9e35481f30082078c37345ef8bde032a3dec7bd103e26a23e5c6bf031d1f2635f869d0c7a032a3e3c30304e91f1603c807b00450d1e1a9834706951f0e4a8833713891f0633f865e8f7f14342af83950c3600242b147bd86620cbc4a947bb986a0f246b6436b8d3e0daa3dcc58f0ade15c400747b78f760d4a3dac40d0a451ece5aa87b2829701040a540f9932e03e44c947b3971a13d22fcc099013617e23d8c16507f91ebe01c868a8f5b23dc4d684551361176e2c785710bb51eae764841f08dd1ea60ee80b6828f051c23e4327864e256218dc31b0666258a3d3cd6304462f023d2cbb302551e8e6ef822b044631d23cace510cdd1e4613b88e28f070ee46ed45df8bbe148a3b5c36100d51d9e2e1846a8e531ca4607475b99e6089c6a2474d8cea3cba39ec227045e31da396c227045a300a1e7cbf704560f3a1c7c38f19151cae3958d8d0792312a395c3af07623172394c22318751c9e6a48d148e4733f41118d448e3b089c603421b8a82086a38ac9f70812279a1c0c3811add1c4e1178c848e1f2f6c1178c2e8e1b))))) (q (q (q (ReplayFast.packedGroup 6 0xffc4e6892b0ace047c1e4858882e3053400f805d1d3203e412a825907a2026e7b1809a829b017474c8259027f27dc1ff89f881f3073c07f409b8d02188a042ce2908d63d7a02ec01f04aa01740bd876880bb007c103825500ba3d045d98347033a03fa02ec25906962ecc07082f10cd60d4c3ca8347013a026c02e83750bba0384178805d16de2dda02ec353093a1e5200fc0e104b2017400f8255040e021407c82f1027e059c330838d0fdd04fe250877c81f30164059807900f6073c12c84cd07fa05c40c5813f0cc20e341148b34810b092c12a805d003e01e403d8179068a1ec47888085086e1a9c0bc849f04b20f7c22182a504ce3682042c0e105e2133415881e9105a213c127820d1021007e02e81cf04aa081c12580b3010a03e4172814d003e08d40b38436846b073c059814d003e037e1c987171ac61e9c06f414d904a15040a1862107260c4a00fc01f0a3e050c788401f911603e47a082590aba05340b38145003e0d64311414d9302222c0e780f91e82016403c807b07fa04240a68003031f098c1ca414d81c22ddc18c854c81f30164059807900f6073c16380e105e213341fe81710316051478880f90f3210c207cc2590aba0384445839b058a19d4708801f06461c3407c40858496095402e808505ca021453f80b3039e063c0a6854109ba373a0c7c46509b6373a0a6c34b0fd60c3a042c34b01660d1c03c807b01c20bc426684e909de138427982a30c761bbc339867f03ea26fc11a405d831e0a6c219825505ca092c05a80b30d4e09643c4805d0a820f3411485de80bb038405a80850f1216bc02e814d0c3a38b439b84b2829b053430d84950fd916be05a80b307260c9c6b140858d4e00e4042868b1d9216ba219c29b031e0954103824b016a1dac2194471977a0cb4311443381c20bc4445839b1d320c8c3dd83270a3e1b8c39b81a30c5e196a14dc18f08e2095417280b3016a10cc14d854088670a6c1eb85d70692038425387890eda043401c843307f911c60c780e104aa081c05980b506920bc440980e105e20e6c74c834904b2129c3c4876d001200e46d0847110d91db6541876c8f5f017c74e476d810a017c770476b81c20bc439382b10f5d063e12a818f0ed30cec41547219e7a3682341c0e1019d05ee0e78e5102f51a0627883c90e79193e1e48c4086b30d641e48c5918150d661ac8d928c4726c41ff89b28beb01240864443816a00e46e78a8309b20ff400183a5088610c22f2c2b100ce01aa2f0ca690a9229922efc6770cfe196a138caff0d0609c2258c50319ea265210ec825122a169c275821c88f70bb41d243a787363bcc1d343758c9e0dd2224c5270be90e4e232851f09d615021b6c63d0c8e1792193c33b111638b41934359844e345a186c7b706190c2602c84d70fd9019e03383091e66208a180cc1b0776305a17cc3bd1a6909ee38387b6846b08d40ec41d59b120f24622418f84aa0d4a0a3c71b096504c60c786750cfa2d2c74240e181c21c9a07fc13304b23682070c14703aa038409880ff035a068c1258dcf0d0208220a3c1d501c22ecc098413b9ca6082207ec7c3066a0ccc4bf40e785fe09ec57340e181c203940ea80e700f601e407e81e70ed103f607080e700f201ec072888903aa36e4095876901f61c840f284f303d205e42188f13082e1a3c1b9801d069603f409d873f049e1e7c42785e9041a112425c8816827727ec4178453106503f61b6882c81cf038407285e081c303f4073812503aa038402c813b1bd61a2c2ef413b81c2016407e84271e26108407381250bbe04ec17c843511ba129c0a342f983aa0ba43458361064e2d8209dc0fd01c2016444480e7084e177c78981250ed61db425c81d505d21a2c43a82f881c30dcc07e80e101ce04940ea8d9906920d8409d868b06b104ee1b081e70602184c09d43598bbe39440f28ee0843f3bec657821f0c4611ea07ec5e103aa0e4c02c80390ed2017c09580fd01f6396c28083591b72222417484b111160c341938039072a13641d2854c896312c442d47a58a1a3c2a39ec73d1b15178672d8de481f303e42f0477598be0a745fd439383aa396c28083590eea0ba43d284dd09c20e4c41387690f6e017c05b488f958626ca446cd2b19a228046b948898856143c3d2c1d51b9e1e92443cb6306d1207e1138c7a860b3d2c40f8798832708f418240b1832602c2442c2271a0101fe3ee807e8f6b155c2aa87b50c59220e3b5891507b121960db817d16bd1b661af86d8879b21941e642cd85020b322f0c98d0812265a0b1c16301d502a602d80a8829317840a44881891a236a43fc14b040916762ce88d48db31dd4178462d86c61b62049c62d012521f676b841c90f70d0473d43318af60cc220ac4970829085e34c8a0a813f027c10b444183ce110229cc1e50a7107660ec8014812f187c04b46d98d521b6225ac1e3096906a60f381a8812713fc049443d837a10f206cc23f01b1056620e89151b45055e43b815902ae3192173c00905cd21e611f80ca81c703a4071802290ef33146a08155190521d643a8339065e269a43ac94f065a259a18dc31b1cad036606c80ca88e711cc0534873880a22b2066c27704ea03346be487183e608223dec1fd04b90c9e3de89e1064e2632254c071131d1076437841d0951132e33a84ca83930724581486f8522) (q (ReplayFast.packedGroup 6 0x10d444642538aae0e5400585550d52096400a862d0cce068c3df86a2835f236445288c7024223420d1c4e504b200542068ef3035e09e20a5c5570aaa1aa40d783510a460d6206ac04103e60d8c36c8208818f096404184a1018e068c1ef8776818f162c12c808309423c742ab85550d5200543e583df018e10dc4068845085e052c40580d50e320bf2063c3df0aaa096400a85570f96020c12b84a103761aa40b9803701c603941ac8f2109ca2a9c126843304a60bc440580c688670964041849f0412080c5a783e90e95052e12c808309423c742ab85550d52005421b880d085e170406a86a90c36052c10443db87b60fdc20089fe86a30d241a8835f0b490d6612c80150b820d620d4cddd0352270a129c40b02d6094c08582f0881700d40cf867b0aa6014c2058417035a1a24210843308961a0c0414433835a0d8c1af879d05e1102e2058806882f21c402041a3882e096420581a306c20d8c2cc887d1691105e12c840b035a19ec1b1868906be17fc178879d0105102e215803487b337ec5e6417f839a14040bf431582860c521ebc23b04110c563fb831483471a2427d8f0682c7068c0d385a88187030c0b141db8d5a076a1d3cc310516304a0edc1db06f909c600f835f04e107de29b81f6873f102c20e439383863c7a04fc3550b72027a0dbc67505660f3207ec6b504b2005407e81b70aae19442aa869c836f03f40db84190e4d06de35a8e051bde154c0ce8947071a0a342af853706a63d0c1cf833b0a99066e212872681fb03f40db838d051a1ad42a9819f033a096400a855f068e14dc7a18727072a18940cd438d8a1a1c9a0dbc0fd0d6a154c0cf8259002a155c2aa864110ba04da07ec6b50aa606dc6f78b091c0a12142a38de309221fec1c685a308c6116407e8a36871b0e34231845914a50e361c683931cda2c9c4a143939236115c490438d926e115c49d43758a6e37b41ca855f00122a942184359868e19742af43478a6a153a10ac01900120854190432384ba0dcc1044319983a0f2469e430f81c2020a025c52100960b441d24309849a1c1a182c6a90b1d0bee17d8df884cf069c3f44241918e100c51641ff83fe0972026c04d05e1060612e8241041105060c0814104cd0bf612b82f0857b0bf417842a58d0a1a3427687e5023d0a8e0168b0101f10a6e4cc8403116509ee3d1822884e3038400f8363100e0bc2034c30d0d1e01a2131c33b0a6508a60c1814d129506160c28efb1d7d08862bf8380843b3b1c43c41b598c6089c6354191832228ac0e1892a8323072c3e74171859e0b544ec41478d3218da08fc6770f8103a6074817d007210ba084c0cb05660af207cc02d03d9037e57f878e81ab08842f784168133023c76086dc80bb358c115854a803f017400f8259013203e40848e9714261a9c06f80d5039e127c07f40d581c2035476483a50e21042600f805d013203e412c826302ea157438d87ec81f30b9412a80e104b220dc728824b1d2e08a43268657122a384407c82e704f5037e213850d0611026602e8109028e047c0e7805d01323d0407f4099803e047c0b08079039e092c084809900ba0b9412a80b3043a037a084c01f023e05cc0bb81cf1d4203fa04cc11f039e0174172801f04b200ec77a81091766394475380b70496064404c8271079e397204cc05d003e047c0bb809902631fac235409980ba007c08f81cf021202dc04c8e51176606d412a87eb02e1042600f805d023e3bd401d80e1039e0b9412c807902e6058402c80b307fa047408485f50535047e02e8255003e047c15181310676358a151c0e11e82035412c835306921a9c30e8ec908f60a6e566872084c70384308411f80ba007c12a84270fd611ac042c3530ed1017602e801f01c209645d98e5104aa081c12582f1010a1574114811f039e3a9c0da80b701321c1c50f86c5074e1c4411ac50d1bd9047e02e8259010a08a42ae80e104aa0bc400f824b040e39445d982e70e0e047c6be86c5058a026c1c6411f84960384173870704b2157412a82f11ca2193408f894909ee038412582e70e0e09543db802700760c94070824b05ce1c1c12a87b7004e00ec18b82590aba3a642a382c701c22d7c12c80ab178204fc1278bbd0daa0da439a87390dbe1b9411a8a751259021602e801f1ca22ecc04281cf036a02dc04c826304cf0164071426380ba02140e780b7013239445d981b501c20954178801f040e05dc1318e29058a079c07142639766095410380e105e2073c05b8099069619ac0b8c2a301c5021600f809b003e017412a80850cc21da2042c0850137109c393408581c209546cc8e99069218741038bb304b2026c042405d82e2016400f803701c218442f8807901c2095402e83fc82e3007c0708836829b053477687d0829b333c64581551ad5047e1a488690f6d017626682f0803f047c02e801f04aa3a6412c814d08e220aa0a6c0e1087e211c1eb401f803e047c02e824b040e095474c817b1ca22ecc163814d090a0f6438a414d81c20b1c0a683d9086a1c520a6c38d0c3611fc20887ed060a3d7a08fc01f04aa092c02e8e99062e394416380e104b205340b885470cae289c4328bbd06d21cd439c86df0dca09645de831704b20f443118f63049e047c1e383c50ee9093e4b983ff12e1047e0708259046a24b406b8a75023e0f241128cb2846b) (ReplayFast.packedGroup 6 0x37a20bfc0e502fd0dd613e835d19790db62818e4903d9090e121825c86c30d8433043658ede26421b1c22f036906560ca810b05120c620cac28b03290d86426865886730ce406b8052804b00943674295804a0a52122c02504890876012821c86bf00942234109804a04221acc0250bc90d46012881280cf00940334347804a14f2193c02510d10b3601282cc81b3009406c41a3804a068a136c02504d90c36012882285db009429d40c9804a03220abc02502ad0b260128802855b009440042ab804a17f2140c0250f9109960128678834300940d04261804a1912107c0250b6d02e601280b883df00941fe41c5804a0aaa001c025000506e601282ec826f009409b41ad804a0a020d3c02504c1067e012820e8313009426f411d804a0472065c025019501ae012806a830f3b342088e1e82e3009412c80151bd206242e0415f87e610043a1415d84fa0a4465f41478526042a09cc0250b02006440e4073838601ca095c5751b41048e3748c54823307140dc897081eb24141648910817b05c42a840bb88060fd446740b181ea1a9422a82ac803f1a9c2e180250bae007c301407580723c82029cbf30792334a013c03b004d0106020822b045e35ea020cca9045a324201fc04f0dc21b440588eba806b122c3068139037a1ce439986e50e5e1de40ae815f1c9e11b40a389ed017a152403a402f925224b447388a50d2a24c2012c417004a00d42878dcf005e29ec0128035084a067c21581a702fa1a240d6841f089600bc33d819f098e014c0d68a7d153e04ac091402f804a00d421581ad0cf6067c3448425083e131c22580530256033c2e1836106be0d2c19483cb16c900960128aad07922f42012c36d004a01045518029007e2f341ec80bb005e07b205dc36106ca08bc1138ac51e222c5a017c6f30ede0db40178793178d00be01a842708322b94017805280830db40128041017629ec0c38a7d053a00fc08c8aa8830f00b46f58a8717160a2c37a8773061a3c3208cc02d06c20d942a38587045e099442a8119152502ee1e5805280830d8c20588070db100fe7758034804b0d1c01a803b001206b4346867b033e1a242c780250ac60c9c1a84025806a00ec01f867b0d1a163c57a8024807f2b941e48a7c804b0db40128041030e0d6414480bb03de1be401f851507922ab45498a850b2a0e0c29886ec807f00d401c8041158a2a8c5cf8b17007e0894295436d89fa2b621acca8707922cda0c3c00b030d0d4676680530256201c0674347864e0d1a017c02f17590d1e01a8039033e03fc3a340df80d2037a193c67b033e154a186c5e900a50bf61168223196907ce0f98d0e854717e41f5429b89d60f72133c62b14cd094e1e48221877a325a0f9c22d1109072e27f802f0ec5037672e825907f5000600081f080ff01fc06e409f8fae375413b402f8dea1dcc37b8031053a164c3a9802e8037006c04f40558a0601520b1c1a502c506de34281b683930d0c37e41b1839612dc5af80e10391029626980a4834700dc4244157839e1a420aac40b0e59052e12c814b1b7e38b42ac415382a6353c1d88c2c82a70ebc1e48c2282970e34785412d82ae21dc6428153198d037e2868f22811315ec04481a307d20e641ce81f50cc6037c0a582eb04b9037e2bd81b10112136427484e301bd048e0aa87d281bf1f242af4089844215ec1f483990e4e136433181f50f1e02240ce81ab025607cc050851d036213a427284e301be2ee40918253029e2d1c5db812d02a605541e487bb18a2179c1a942538cc6037c2bd83e907321c9c26c81f50f1e02240ce81f304a6373c5db4253825a0f246268c09044a0a8a096cc53025a344a091c5070a0613f46c88d6702461722110c57b07d20e64393866303ea1e3c044819d035604ac0d181f301420b7412b837301be094c14d870d07be0882129c4e509b21d0444180cd0a5107ce06784c9098639dc24880cf1c9a38140f9845708b223b449d8921087a250a0f9c1f3080614fa0f9c85f11c1068e2bd83e90a4208220a5c6af08e9048e405836c81bf15ec271832b01bd015602a8995024614b411782a3091612c209ec0391465042e67083c917fd035613e8318818f01a42c5858d04ae031c393828d16e2096400a850d07be10642138425072a0dd429c8347000e002c085813d06520352085c53904b200540b4834b0c121e4206ac26710c215343c785dc818f01a4257876880d3096400a85550aae1c9c6f68395000e0024005824d0b16095c38380690ca2195c32084a10f96155c2aa86a904b2005433383cd01aa0c9c28d854c80d3155c39383950012093438382570b16002c0038ded018e1aa4034820903e61b9c02084870d722d3c31e84bf03060c9c2a640698aae1c9c1ca8009049a1c1c12b858b0016001c063855504b200541038069029618b43da81a302160e820a5c557072a002438380690b16001c6f685550d52096400a82fd0742052c35f825282970c340a585a503050c3634481a7033e05f40a542fd8aae37b42aa86a904b2005426582fd026e067c0d68db90f560bc217ec63d1d92094e3a58dcd05e101a62c58557072a002c3548253079a0bf450f830d00d23aca17ec58b0aae155412c80150f96155c1ca800b04e6001c6f686a905e2043c6e682fd04b2005436c8e5b0a360fba17ec6430c7a186c0c1888b064e))) (q (ReplayFast.packedGroup 6 0x17c35084eb07be09e450c830d0016040c0f780ec81df029c41f401180223cfa064c1c7038223d204cc0990b861a9c1638989093e180c2ec808707fe1b02056c16700f601e426681ee81330b1c4c48584811f073c74380590f8a05040c1406f8c52160c2ae88f70a92001419f806f114a020c0388353191d01be31485830aba23dc2a48005123224cc3998779067e01bc31c85ab120a0d4c14982711a8901be242848d1d4224aa02bc0690f6600fe03483048067096412b88c6800b00144b680fd01e6259402b8971007e25cc202803303c222b201fc0f312ca00fc07e800512da173402b89710362114c78f85ab081212144ad85bf12ee01a41c14057807e03cc4b280fd0d3e015c47380e1115a071c1b887330ef213144bb895b067616c47898485092218d44b7405781fa0014090896c807f03f401f88e705b2256a01fc09901fa0b5c4ad4005800a00ae4b88401049e0964456400581921ad404789610bc6096445680fd01e625940f488e707ee25ac2b980cb0c160b6c34f81c306e21ce4231803f0e6a1b7c466802b1d7603c4077818d015a1e1439883570fea09344a5895500de001435e8db7026a19b42b4856b0bee17cc29286ed0b5a015a09ac709054e1e1a064c0f312ca03f40f488e705b61a7c0e183710e6a1e14231808f12c2178c3f98973080611244568c490b56077404e82710f5237743a283ed0192008c01c8d7e81e738144b883ff04ae25ca04cc1e712c9023e04788e701c2086c456408f81fa0b4c047897308c6173c293869b0f161cec1c4896507160954456408f81fa03cc1ad8259115a023c0e080990db6097c38482610cd21a7c349896512ee09444aa894b011608dc15d820b041a04d4770896284c303f412c88ad08c6270425541e181c2239a07ec1e101fa12dc12742299c3a09820f0c259115a100407ec97512e2078412c88ad01fa0fdc4b540fd845225dc12c88ad188e239c3588e051d22259434c879b01fa27044b0819b0ff908a624d8e9a83c325c46f1897512e238144bb833b03c2311c4738e0512ca070c1148e9083c325cc0f0897683cf079c332897083cf095c0f38972845312142488e6d12dd086e0f4840112e107a6584897301c2100c45641e781c221ca0f0c549129502a61458307041d000614c85070b26370c233877b0efe1d3c37c8001081d010e02180a8837306e41e083bf18b906e66c483cb188905ee2d98c9b076a2f9a0b8cbe9045a2f720a4c3ef0356113206dc0db0719051e213842b0cb1036642b845108ba294a066c8ad11022352053c291028d019e06b832f00a5006e12a85c301c20bc415880cd00ce006c00987a701c2170c17880cd016a02cc158859f061a062c74c8b5f058e097c2d5894b134a263c19780a6819b03842e182f10566006c2cf81e7019a191c285863d059a1c42066c24b0b3e079c066832b0b8e20c474c812a819b004c1e780cd1eda18747288312819b170c07082f1058e004c12f85ab018a09bc0bd8e9916be0c6c053401b8026167c0a486a70bf6006c13b80cd003203620a4c50f01c2004c178841f084a10ac00d8dd5070e191c0678dcf02130e041144067816a02cc03381ee8037170c71f82b105660964009841f084a10ac1258dd5055a0a9432f861d04361c040f7868304f5004e32a86530c7e1d9c2cf810904ee004c57683430caa1924329863f0ebe006c07082f10412092c43f410982120a2c15c82b3041104262e386530212006c32a859f03ce13d42dc84ad172104260a486490212195470880e1019e2dda0a4c1090b3e079c5b485c709a504266ea859f01a22b1c324863f0fba06e42f1828b03ce194c32a85c70ce205c4269825d1c2204aa053c94b11ee263c4d280d7110e0a7a00dc0a70b3e006c13c801904ea1e647b7850f07d219241ec81e71baa04242dc84d30272192432a84c10b8636740a481e08213167c00d827504f218fc32480a700323dbc1f483d903d604240978de30f3237541a48149849208640678d530fc5029e00d83d90f2d006e00d800b0a1e0e5200dc59f04ee006c1a182ff0a1e167c50c86550c9218fc0f382af058609740a480a703d20d542a2841f05e90b0e2878392855f0d0c157401b8686143c00d82af855e0ae415b82c28037079c2cf850f0c7e192400d834304ba13d419382088037052400d43e987b2020a1efc23d04310b0e2cf81e705160b0c27a824287b3171c1ef83938b3e079c27a830485f7191c31e850b05f6032c09b894885f7194c32882fb030610ac39342fb87d209541f482fb1ce61a140fa80e100d20f642e585c30b56127c1f9879f012a2d5c16b839287e739cc0fa826887d301a41efc49f0e8d0bee2cd86850ca601643288aa7121e3b4c29b851d08460bec0c143d98b860f6424f86ba87b3194c328817e8743096400a84f483d308cc0f485b8854f2a6c15341979536065a15dca9b0d850a2e324863f01950a066ad828b1a4106b60d68259002a11a415d853701063bd42858f450bae17542e98259002a02943a541ad85760e8435785fb035a142c12c80150b7a13d414043a18576142c35785fb035a157a15dc3df0fd6162c12c81370ba6175c0418f1d05763c64040803707210aee0418ef50e95037e06f81f6854f1b0c3b282a70a2d055e04e81571d4d0ad615d82b504110e763ed89f8871b396c1f743838e4a) (q (ReplayFast.packedGroup 6 0x38403784b9090a051401280651e7a19fc3c0878d082a101c01981070c460ffc5288a1102b61d5c39d807d14ce0dbc03d407d896e126404c8df51779019625b812b090a01bc010809d00fa0f940e781450006023c1e983d504b20ffc6d880e302ae00cc33785611ca6063c20a82870c4e188c0328a1d139e08345e0407d8f1e19fc72a40338f8a3a9a010c4b7090a1d1c02b840100de12dc0668747002a04ac24280330042002c00a803302761c42019c1450ae60a14208878d08fa19f433983d5089e038c1cc861f1e7610c2010c4b702561d1c03780330ae6050425e84bb118e0b1c1b887350dbe236c00a84b9090a01f400681af0042396479c82e501a60f2414682ab117e061439f407d918e0bbc46c8091117d00ce1b3803280df12dc03e806f080209642ce407d80fa095403e825907fe29642448005039e12dc095809d090a2ef41258623139e38ac50e8a1f068a1ebc67b407d896e121402b874680f709545de406f896e0ffc70d406d86e6017606a807c806b12a445f402f8bc226d2006c05d125a02f4498803500de00bc495805d125a0fe405e893100ba24b4006802f00ba24943ef802f125601ec10580351232073c045809d13a21ccc38280b700da08c447b407b8156073c03d802f1256017449683f90266249203dc05d125a02f4498800d005e017404a806d005e00d40c88919125602f4498805d125a1f5406388ff080a22940e7807b00f2027447b83350e06085c48b873303161de42668edf12523d1c34781790309031e12580ab80ba00bc3ef4035805e017412a87de805f39340028035017a01742ae88a5015624b449888f7005e020c2a480710922328a01acf41006a24ba055c0bd1262393424281df00ba01bc49640359c9a001405e89311c0a246419b893300ba24b40558ea1006a1244494408b817a022c49840bd80ba24b405c84031d32229205cc05d125a0ffc495405d84ae0174495825908022292045c33511ed017612c88a5017a249412688ff0116084c03488f70f42246405c892f0d3e031c02e80831d4a096c3d3405d80ba0c5c1298d4a818f02f4492821300d223dc2a38259114a24640e3806d00e2017400283171d4a127c2498485126239b449440bd84b20fdc45240b98faa02f412680b8817b1ad42ed40b984b2229405c83f7124a06b403487a111ee2f04112822117cd02e612c88a507ee24940d6806907760f243d088f717be08945e040a5822a03f2006c54911ed002e003800d001502363cd8574801b096435a883b1612023400682570b06076403486b50b1e39c434b8352811b01a41098257049a160c00388f7136a26ac11e89a5130e032404682db14f215b4398870910e208e2006c257000e01a42c286ea801701a4095857300160fbc12b874d0292091c06c80a48017001c12b8209049a218c210812f0d760292004c4f1070a044c0da400780d23874302850f0856107c7808395084a001c004800b001a02e405e86cb0d6603c410440bd8c0a170c09785ab1c3a031c33a86af01ae02f46ea87cd01ba1d840c182c10a0a098a06ec0050a22053206bc12f185203f43e6846f030e0bdc15f8005067630ac0f081e8818f1b5c70e860703d6175c05e87cd185102e63028425085604bc7808ef50c6620e400280bd0a2204b2052c585185101a603480d70b0607642868ded025e0e54003858d0b16096412b824d007e037c1048b71051a02e410281a9014a070a034c50d1b9e37b406b806901ba031c0ed83c704f50376286839500120c2406b40698a1a040c286839500161b4c06b813700d206dc0a940d78aba035c6f1874681af14342ad853503ee25240fa8e970496095407087a51d32064406b8087046a2d5c04a80dd06ae052c61480fd1206044408a8c25185612e45228a5f139a0f8c5e7820d0e72286c0cb8a1f02a200120a5c251059e0b5430a89d881af3a5c74c81f70a1a25240fa825501c20b1c138801b055a0bec329842b0bf6052c2e580050636014c2d5819116ae025438f80d708c23c7a0b8c171045e08ac61d405784b2005402b427986ca1bca13ac087070d03d651f87f112160b5c4a040bd8aa202f407a42639aa6188a007cacd0aee15ec007426186c20d4a12fc50f0b3e0e8209ec0d5050102d635d8c28816730bc1168565183e0984059813d04bd02ce6178565045a307c02f8c29016602d4125846502c60ee42718c21007212d4104426181da304c14480f701f9097e0fc8c2084a3038412c80950e3e0b6c12a8b56817702ec52383f711ad093e3a3895f0e9508f62da89b2823b0fac2e883ee80470164712805f02c205ac22080230a3e08f408e423780a60a44458421f871e08b440c421b81c2384c35b874683b7060c5f2800482a70dcc47140878c82195c32586510436054c0ed860103d6038412c86c109360ffc043421b81c2054c32b81db0b0907be0d881bf12cd054e24d81ef1afe10640fb82090eba054a0f7c12b0ae600fa017c02f11ed07a648c89310d9224a20f3c1cd01ca36e20dac363036a089465a406587ba0d3c23c821f00c9078608981151aa1070e0d783f71035069e0658303034d070614b829902150636018822d052e374a0a0c8d10802293a06ac29301a904d620e826313f5048615a887e82073c2c0348f2c81fb2fc41e48cc881e70bfc0ca40f1849221fa076c2ff0876) (ReplayFast.packedGroup 6 0x63407e41358f0610ac6104133826604d407e414b885630c209ac09318561e0c6108069185e002c2158c310cc2099c2c38c2c8267024c0698783184201d40ed40938f06308421287831842109c61881330f0630840348c2f0232024c415413397b603f46188783184201a46178419184e072c614411586a6057c1a540c784fa031a04dc09b1e2501be08a8a2d0202036c51283f700dd04562c1819a820301bc2008a2a812b0f5c0704067812a07ec134806716ad03ee07281a081e303c448140ed8192163a06dc0c9042502a62fd80a880e70e7c0104057907a0e9a00ac0730105000e02b849700ae39340e680c901ca095c001812b0296079c2b9816905c61c9472d879d002a3d0c07d82651dd213943c8400385de015c07281cd01b603b40b1816700061e7407d8101074a136427287d91b9e0e42076c0e510c21684726812b00ae03b426d847681db039443085a11c9a04ac02b847701ca2184726812b0192138c2758f431c4e0f3c0d140db9c9a04ac2b980e501b61c44726812b0ae60fc40ba40db90c20fba02bc05704ae036c18b813505c1036e0728257039a20ac1a58143003e05f2026c1330362013406d40e7825e02b670b80e50f6d023621680270861016e16484a6809b071c056401f801e0444041817902de130a007c08302f205bc73a800f0d5e0232007c05b010605e40b78e75049a058c0928373001e0c5c06482c70256068c2b98f1902ea0c94026815703aa007c5318a2b141e29843158114809b058c06483bb077a15f40fc80e7009a0f4202dc0c90e9a020c0bc816f1cea081c0d381ab00b60b140ba80ed1782068c11381d507760ef42be41a786e6058c1a580c90e4a020c0bc816f1cea09341a888e30f5e04aa003c00714d5008e00380228347001c428419b800e09020ccc007049d065e003874881b7001c0f74075800e01d201ac0070069010e003804280fb001c03e4015802a036a0cac007048504e600381388177001c05d4191800e1ef20c7c007064501ce00380728303001c0c0418b802a0c7a0c4c00703fd033600380cc830f001c19e417b800e06ea04bc015012d05d600384a482c300540e24137800e28ca099c007037d04960038f1c823b00542694119800e29ba088c0070e8d042e00a818881ff005426b4081800e0202041c00701050386003825c81af00541aa40cf800e22ea05fc007119d02d600388d8815b001c457406f800e231a00dc0071169005600a80078036393400d81cf01fe1c9c0038f0104e1006e056825900de297c0858119000e09c42d582c701c2006c12a8a6114561aec2938b9c8037001c138801b0b8a373c39340ad81c200340378007058e096412a801f02662ef204ec22701ae02fa00dc01b000e366400d82550ed1006e728800704e2095400d809d1c460c6c415409d813a0384037825516be001c138801b0b56081c1258e5117660b1c12c831702c20bc4162839b0b961a140fa8b570e3e033c135409d800e170c138406f9d42001c0cd8270800f02b412a806f000e1c9a037c06f013902b605680071afd02b603780e10169021e1a08da7099d01be10481e3049609540378087169e3d043938ea11d3202b421384250249021e75080871d320774778872b02222dda037c11d0412381c784806f026e08bc395416b87ae0caa082c41b090102f605e810482c7015c12c8a6a818f031c69a8d31076e305a0b0c32b0f6d057e0a181d282b7387447141578c9e361a011c037004505560648f38811b03240464153898a0d4a026c05f00990546287808a82971aa43cd4149849a2d3a0a2c2d11c61050611b828f052e03f2058c507016104de12c888e826b0cec0a183288267117c204412d908629cc22d412586a604d208ec25904ea1572031c373018a3d8c17f816d00c60d641394117884e198208ac36b0e6a1e1421c4087810e3a5a088c259005e118c085c0e10019041e2dd829104fa3302081cc290e46201207ac11b001903ce13e8cbc81e3045c26a40e389e2354c08d838481bf039418740dd845a311206cc2fd00a5035e6f381f0819301a43934059801e016430840c7818e0eac60d40c7875a0f0c69b406d80da36aa05ec22f103d02de10c8619169d02c62818dca813b096407080f507fe212a047c2eb072d00d601a800480430654149802080f3017c10e405981c2049c0928154809b1b1c79f400f806e05ac0b0817502e6202403c808f1d0e0164072800f01c6016c030809d0e8d003e02c80030162219c2fc800f009902c60af83db07f60cb42a640ab8d5e06b43dc8f30811f3a1c02c80e5011e184c001804d023a04aa04ecf43025501e60b982571012016404e81a300f21d1a04ec17302d605d47438059006e095404e82a300c206ec071409d84aa095c4048750813308b461e409184760912031c06307bd022e009852880fb0bec1ec407b8332058a039c16f052901be0bd85ec80cb07941a3403381e61072012c3cd0572069a010c10b063209fc0ca401f896e008412c807b004a001401080e104b20ffc496806f00ca28441678ec3004209641ff806f0066009400280651422038449684bb09721b7c3aa878500e6038412c892d07920ec45598e6514ca007c528406587fe09640328ea914a10196070825907fe24b425b80b1027d00ce012802104b20ffc5bc4025804209646d484b70256)))) (q (q (ReplayFast.packedGroup 6 0x2441a0834305fe00d40048685047e398c00682e70042041c36b8016801300b4002802f0476016c04882ff028a2d3c103803506860d041bc807b0d0e0c5c290800300121e3c0f58e3509b61b1c036807300ae02bc04b80cd004900be01680090256198c02d8b4f05be081c00180c9006d00160648003079e04ac11d805b006a00bc0ce81d103ae3a7400682e706720012017c23b00b6000c09580c9043e081c37580091c420df433b86b30f1e019471a85eb0d8e0102016c00903310096251813c802f00d40648003001200bc08282d9057e128c01640038192081c00b823b0006001c7884017804a005c10380431c3a1aac023808b00be238a023c04304921b2c0354043840e010c0238007049201ac100870b04060e94273406b80862d3c2734047804a010c00b82070132022c02f80e7120215943ad83c11851005e1038047000e144c00b4061828200d200bc0470192008c06c87230e52044c00b404780b60024331809c80873c04012c207004a01c4011805b0476010c03487230e521c3408d808301ca0032021c207004a01c4011805b04761e9a012c207004a016c11d808302e60324097800d01e2089c28c801510a5009610380090492011c021802507ce020c011802102f201fc2184025840e008c0108083004a05e40688430808f081c011802106ee0de4003824900c201ac15b804704d901860b280828043008401a405f802602641a9804f82de1fda019ce0500b5005e097800c80130324188800901061a02004c009016638140374009840e002400b808b03be01ba00bc0090066081c00b8311009e0184092808102f605cc164816502de017c04c80870cfa19cc31f82ed0c4e0d2a043c315010e19241a54087819604bc086844501d1017e019804f059205ec124837900be19f4090405f80660de40b7816500c2020400482ed019611e4074404f8012081c0648311025200de071800c801300cc103801701920c440bc81770012013c006403381920c4439483cf00ea07cc1e0870c802f081c02f8061010200dc0388017013200cc01a401780be0184040803701920c4404a8035025e005a019c061010200dc0928119003e00ca02fc3110192017c05e82930069017e10383848067008413b8185053500961bc8035004a0082011c0df00b2184441b83971c26032400382491e22008c386872301ea1ca2011cf11106e016401180590e1623ec1858c28804700d41658102802f068c05c80f1014e089c2a14007800e0d0404140078106050c00382dd04920dec38b8125079a2c2c00b4007810609240a184cf0ce60c4c2328675010e023c00380ab00be1d1413780350d8e008c43780328157020c0a184cf0ce60c4c124846509c607440cf820880e3107401a400781920d0c30e80071c1d00d603880b7019202ac1b3803481573934038403580e2378c19d8353015600d40418c8e816f38144f34033804200cc79a40b5870a0a440da40959c2604640ef400380060252033c00300cd00be001802e8167000c0ca40ab80060e72054c0030271027600180ba8133000c0c840938006063a045c003030101e6001818880e3000c09f406f80060442032c0031c5d016e00180e0809f10a409740498f1e2d9c08e404581fe151406b403f85060c6201ec6f109a21bea018c5c30261005600083cb1851004639483cb0e19003e0b883cb0701000e007801101b6000c1e483c50192048c0d1400f802215cc00a8f1901b6000c1e483bb019209340d1817501ba358c0ea8227001e2f0410480b70275005678c81750e21004600886b50255004607680150ae2000c1d783c90192004441a872900620e8c022804900b500c638e872a802315bc00183af07920324008872b045e2f82008c57101920e8c00884f080170a3c00040038006095c0378005001600c4199832f131d00c60958573105600fc1a9401b845e2f9a005c003000a095c03781bd0106093400582c70192036c00d83330e7a0da410587310e1200c4006803d00e2013c5f3403d819e39f405f40318006020c064801b043e095c0a9401b81b60052001c0790016000c752812b0016081c01e80c9001a006c0d186bb0f9a02ac1988f3700ca00c203cc00b0006095c01e80c9001a006c24e812b0d76068c3e685730156026479b80a90061006e629804f00362054116801f105500f60648c5d078e363a018c0c90e79002e005801501b6068a00acae30035002e12682090016032401886b501b63c242cb84e7045e08b4307882b02f61b8c00a812100f100c612b82090016032409585731afe1c440aa803f029200c40068da501060d4c10f403180de043c16d884b080202d2016c7131ab10006018800101161e0c6108069185e30b42c38093185603dc5ed870f005a0c740a5403181161e0c6108069185e30b42c3809301fa00c404e848317b600f461280b309f209e40f6409d8f063084034808b185e14b40b58c24811704cc5ed80010116065c07e408b8f0630840348565185e30042978001006202742878c2d0b0e210414489b31826097c0aa808a813b00c40698783184201a461785031802024c61880ef10520272099c783184201a46178c010a5e30b42c38482800304d46188783184201a46178133184a024c615882b031a08b407e80010842309a09ac783184201a46178133184a024c615882b026a) (q (ReplayFast.packedGroup 5 0x3af4075842710f500460048249006a1c9c1bb837306f2024c1af805f05be080415b803b018a109c075844102c221ec05080a880130024393842b006a0044002804d001200440098727084a10ac0c180848027004c3938009083e378c2e1801705c621aa00bc0090b861c9c008801705e1004e004872700221094064842b021100460128727001210ac2cf8013005a107c0a8809f002200d401b8069016a007408a87ac806f30a41488cd8805b1c9c004842b00d2004401a8025016a05440098209083e00746cd8f03007a07f401b83b3001a218c3b8400d805a003201bc6f70d9a1bc437f8035016a366c614803705220bcc6588c690fce0d3201ec7270856366c01a80b51e061bc437f8aed05e600dc1d983cb00021dc41488b4f17ae2fb411989dc806f30a41488cb118d22d0466d402580121c9c0a882e50f8e083c2bc805a801300243938025019202c4103806d007603142108037084e015415082e505c63754075814f00de0104032882b18be36546538ceb1b2e18c401480f9007a0db2032c0c9008202c403283cb105631845f58c5b0c6203e409686f7096e123a037c00900dd0156393806d084e061448a8ebd09d6169c037805518be0f1c6c8405580da109c03280550a120f7202ac0c9079631845f58c5b00aa313a037c035053220aa036c03500c707044154009804a0324393820700b6002401d80c5084e018c05183210cee2b341f08261069603940b6835105e1002602d8009034601ae6f1811480cb0f2462b40258e4e00d4034805f0076181421382090006016c04c807904660f5c48a8ebd055211042c882f3000230a40288029004a1bc437a86ff0ee6084467f8cf919fa33ec2f481b280bf03bc05380fd053a0f246af40538436016a027c005009b03f414b882a809308240098353011602640274005851e0012023c15d0ff1010e0a38500806f032421581168067208401a402f83be03243588e0d04c100b608d80a48057029c6144025816207b2010c0c70751006e004805a802f20ac00d801700d200942d5850f084a04bc72d817f1e260b1c01088dd025601240c3402180420f140a6802a80430134010806502020f1c5ce40259056006c0e0803480432f94015401b813601ba00bc2e90435003e239812a8013003c00480c902460f2440a4009801e0f141e380088023004c7b3400f8e4e01d400781190492198c0958de31d460d4a007c0c90022003c10f4011905603241168017007208b40648223026e004468c40178372185a004c0c900363172002c29100a5000e064800500061a02002c005047600ca002c0c9005a0014017823b040e1a1c03d805b169e) (ReplayFast.packedGroup 4 0x1c1b9882a800f1c9c01a8009000e20aa004c005053200fa003c207000e108401d800500b60024213800d02da00441a58efb001e00bc263801305e1003e007805a802719d433b82150315004601d84270186016c21082071bc6371c007400d819203ac1a980c1006238a415e400980b600ec0648005024e03941a983490326187477081a5101e010a003c03507a200160048005006a008c003804f000e001400480230e4e00d400b8062800f001400480070f32008c1248727006a0ddc1b983791c0a024c1af812f00061b2c6ea88fb02a200aa004c727001210ac01a800d009e0034393800500121094287859f00d200e4215801105ca0b8c2948de300fa047c46e837f008a022403340118e4e00240028b7d003205d2006c009000a007c024400980120034104809900e21c9c002803510fa056427585a70eb23b8c1898e17004d0036004800500b201b2004c00500b600241048605000607f415480011852065c097800c8013007c002c0110e4e10ac00480350026001402680178192143c17582dd0a522bb421281c88027002412480110b3e1c9c0a8837706e60de450c80930d9608a2008c0090e4e092400880131c2601c410480330842000c3028053084e023447d81d11b5a104c42c40138022002401a872705ba0ba4031803b018a))) (q (ReplayFast.packedGroup 3 0x246d1842b00c100260038035000a0024000883d04fa0a442158bee8013001c1048003006a0014014894d0dee1b34004803b00b601e4045809907ae02b441b80c30f6e053c0b680fb021610ac028807700b9004613e828901f90036002835d01e630a2004c005000e00d41e583750029001e01a8005000e00341b9801110560024141842b0601004601a800500260044415828305f1004e01a800508561f8401a800507961d02008c035001f00146b183c307960a0c699400d8e4e001c007801f000e0034007c42b006a00143a087e107960022006c0070036068c215806a80130014415829705062fba003c0350012) (q (ReplayFast.packedGroup 2 0xd4002800900060052005c005008d00260048007006a000c007800b1055005e00882088007001c10480030012001402d809907ae005c1548d7e802f1aac0ad4011800a012c010400180220014000829117dd0056415828f0506348a004c035000a001c0048047002710ac00280d50ffd00260038035000a) (ReplayFast.packedGroup 1 0x6a001c0018249002e00d400380010026002a000c0070412000c1248035002200d4002800108560f2402b400180020f2c0064003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21494 : (runProg 6 (evenMask 217) (s21494,get4 s21494 0) p21494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s21494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),(R Z5573 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z6781 u68 68),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,(R Z3119 u116 116)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4616 u38 38) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1292,(R Z5966 u68 68),Z1292,Z1292⟩,⟨Z2345,Z6970,Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z545 79),(R Z4966 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,Z6290,Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z7434,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3525⟩,⟨⟨Z721,(R (R Z5313 u86 86) u90 90),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6560 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,Z7739,Z2855,Z2855⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4310 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5679 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u106 Z2171 106),(R Z6819 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z341 79),Z4726,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z6016 u68 68),Z1341,Z1341⟩,⟨(R u106 Z2393 106),(R Z7029 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3272 63)⟩,⟨⟨Z590,Z5010,Z590,Z590⟩,⟨Z1505,Z6407,Z1505,Z1505⟩,⟨(R u113 Z2636 113),Z7574,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u79 Z746 79),(R Z5350 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),(R Z6620 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2952 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4436 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R (R Z5790 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,(R Z6844 u68 68),Z2214,Z2214⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R Z4818 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z6082 u108 108),Z1390,Z1390⟩,⟨(R (R Z2501 u104 104) u108 108),Z7105,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3324⟩,⟨⟨(R u79 Z646 79),Z5054,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,Z6454,Z1529,Z1529⟩,⟨(R u113 Z2744 113),Z7639,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨(R u15 Z763 15),(R Z5411 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1833 36),(R Z6684 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u106 Z2997 106),Z4046⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4522,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1236,(R (R Z5812 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2261,(R Z6883 u68 68),Z2261,Z2261⟩,Z3228⟩,⟨⟨(R u106 Z489 106),Z4892,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1427,(R Z6152 u108 108),Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R Z7171 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3437⟩,⟨⟨Z702,(R (R Z5118 u38 38) u102 102),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6518,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7687,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3762⟩,⟨⟨Z810,(R Z5521 u90 90),Z810,Z810⟩,⟨(R u40 Z1978 40),(R Z6722 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3062 127),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4263 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5605,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z2096,(R (R Z6788 u68 68) u108 108),Z2096,Z2096⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z300,Z4638,Z300,Z300⟩,⟨(R u18 Z1296 18),(R Z5982 u68 68),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2352,Z6981,Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z556 79),(R Z4975 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z6312,Z1490,Z1490⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7443,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3536⟩,⟨⟨(R u15 Z727 15),(R (R Z5327 u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2881 u24 24),(R Z7766 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3863⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4370 u90 90),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1086,(R (R Z5720 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u106 Z2181 106),(R (R Z6824 u68 68) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3177⟩,⟨⟨Z349,(R Z4754 u90 90),Z349,Z349⟩,⟨Z1363,(R Z6022 u68 68),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z612 u68 68),(R (R Z5024 u38 38) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1509,Z6416,Z1509,Z1509⟩,⟨Z2700,(R Z7583 u108 108),Z2700,Z2700⟩,Z3594⟩,⟨⟨(R u79 Z750 79),(R Z5372 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6656 u108 108),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u113 Z2958 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5794 u38 38) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2237 u108 108),(R (R Z6853 u68 68) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3216⟩,⟨⟨(R u65 Z446 65),Z4851,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6096,Z1395,Z1395⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7115 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3372⟩,⟨⟨(R u79 Z659 79),(R Z5077 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6482 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2768,Z7643,Z2768,Z2768⟩,Z3661⟩,⟨⟨(R u15 Z767 15),(R (R Z5473 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6692 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R Z3013 u90 90),Z4064⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4539,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u17 17),(R (R Z5816 u38 38) u102 102),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2303,(R Z6896 u108 108),Z2303,Z2303⟩,(R u63 Z3234 63)⟩,⟨⟨(R u106 Z503 106),Z4915,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1437 84),Z6164,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2533 113),Z7332,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨(R Z1627 u24 24),Z6528,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2821 63),(R Z7702 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3773⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5538 u90 90),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R Z2024 u104 104),(R Z6729 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3085,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u17 17),(R (R Z5622 u38 38) u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u106 Z2110 106),(R Z6792 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u15 Z315 15),Z4694,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1302 18),(R Z5996 u68 68),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 Z2375 106),Z6991,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z569,(R (R Z4982 u38 38) u102 102),Z569,Z569⟩,⟨Z1496,(R Z6330 u108 108),Z1496,Z1496⟩,⟨Z2594,(R Z7458 u116 116),Z2594,Z2594⟩,Z3553⟩,⟨⟨(R u15 Z734 15),(R (R Z5332 u86 86) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6588,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2912,(R (R Z7847 u108 108) u116 116),Z2912,Z2912⟩,Z3873⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4402 u90 90),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1100 u24 24),(R (R Z5724 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6828 u68 68),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3197⟩,⟨⟨(R Z374 u24 24),Z4767,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,Z6032,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7077 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z5028 u38 38) u102 102),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1513,(R Z6430 u108 108),Z1513,Z1513⟩,⟨(R u49 Z2719 49),Z7588,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6668,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z2978,Z4002⟩⟩,⟨⟨⟨Z194,Z4498,Z194,Z194⟩,⟨(R u88 Z1217 88),(R (R Z5804 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u36 Z2247 36),(R (R Z6874 u68 68) u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3220⟩,⟨⟨(R u65 Z452 65),(R (R Z4870 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,Z6120,Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z7124,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3397⟩,⟨⟨Z678,(R Z5086 u86 86),Z678,Z678⟩,⟨(R (R Z1551 u86 86) u90 90),Z6492,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2778 u38 38),(R Z7678 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3703⟩,⟨⟨(R u79 Z787 79),(R (R Z5479 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R Z6706 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3037 63),Z4074⟩⟩,⟨⟨⟨Z261,(R (R Z4592 u38 38) u102 102),Z261,Z261⟩,⟨Z1274,Z5859,Z1274,Z1274⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z517 15),(R (R Z4938 u86 86) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1443 u90 90),Z6246,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2537 113),Z7422,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨Z712,(R (R Z5161 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1631 u24 24),Z6538,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),(R Z7726 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3817⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2029,(R Z6736 u68 68),Z2029,Z2029⟩,Z3093,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4300 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R (R Z5674 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2167 106),(R Z6809 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z328 79),Z4710,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1306 18),(R (R Z6010 u68 68) u108 108),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2384,(R Z7004 u108 108),Z2384,Z2384⟩,(R u63 Z3268 63)⟩,⟨⟨Z583,(R (R Z5003 u38 38) u102 102),Z583,Z583⟩,⟨Z1501,(R Z6340 u116 116),Z1501,Z1501⟩,⟨(R u113 Z2632 113),(R Z7486 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R u79 Z742 79),(R (R Z5337 u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z6610 u108 108),Z1808,Z1808⟩,Z2935,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4418 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),Z5743,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z6836 u68 68) u116 116),Z2189,Z2189⟩,Z3202⟩,⟨⟨Z406,(R Z4795 u86 86),Z406,Z406⟩,⟨Z1382,Z6062,Z1382,Z1382⟩,⟨(R u40 Z2465 40),Z7095,(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z622 15),Z5046,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1517,(R Z6440 u116 116),Z1517,Z1517⟩,⟨(R u113 Z2733 113),(R Z7626 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),(R Z5393 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z6678 u108 108) u116 116),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,(R Z2989 u42 42),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4508,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5808 u38 38) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u36 Z2251 36),(R Z6879 u68 68),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3224⟩,⟨⟨Z473,(R (R Z4874 u38 38) u102 102),Z473,Z473⟩,⟨Z1410,Z6138,Z1410,Z1410⟩,⟨(R u113 Z2525 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3420⟩,⟨⟨Z691,(R Z5104 u90 90),Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6504,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2801 u86 86),Z7683,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1919 u102 102),(R Z6716 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3051 127),Z4092⟩⟩,⟨⟨⟨Z275,(R (R Z4607 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1286 u90 90),(R Z5943 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,Z6944,Z2338,Z2338⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z531 15),(R Z4946 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,(R Z6274 u108 108),Z1469,Z1469⟩,⟨(R u49 Z2542 49),Z7430,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨Z717,Z5170,Z717,Z717⟩,⟨(R u88 Z1647 88),(R Z6550 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2847 127),(R Z7731 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3837⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R (R Z5556 u38 38) u90 90) u102 102),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u40 Z2038 40),(R Z6744 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3097,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4258 u86 86) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R Z5583 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6782 u68 68),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R Z3120 u108 108)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4620 u38 38) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u18 Z1293 18),(R Z5968 u68 68),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2347,Z6971,Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z550 79),(R Z4968 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z6292,Z1480,Z1480⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7439 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3527⟩,⟨⟨Z722,(R Z5314 u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6562,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R (R Z7760 u108 108) u116 116),Z2859,Z2859⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4334 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1081 18),Z5704,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u106 Z2172 106),(R Z6820 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z343 79),Z4730,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R (R Z6018 u68 68) u116 116),Z1343,Z1343⟩,⟨(R Z2398 u102 102),Z7032,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z591,Z5011,Z591,Z591⟩,⟨Z1506,Z6408,Z1506,Z1506⟩,⟨(R Z2645 u116 116),(R Z7575 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z6624,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2953 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4450,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z5791 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,(R (R Z6845 u68 68) u116 116),Z2230,Z2230⟩,Z3212⟩,⟨⟨(R u65 Z437 65),(R Z4822 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z6084 u108 108),Z1392,Z1392⟩,⟨(R (R Z2502 u104 104) u108 108),Z7106,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3325⟩,⟨⟨(R u79 Z647 79),Z5056,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,Z6456,Z1530,Z1530⟩,⟨(R u113 Z2745 113),(R Z7640 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩,⟨⟨(R u15 Z764 15),(R Z5413 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1834 36),(R Z6686 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u106 Z3003 106),Z4050⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4524,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1238,(R (R Z5813 u38 38) u102 102),Z1238,Z1238⟩,⟨(R u36 Z2262 36),Z6886,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3229⟩,⟨⟨(R u106 Z492 106),Z4898,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1428 84),Z6156,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2530 113),Z7296,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z703,(R (R Z5129 u38 38) u102 102),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R Z7692 u108 108),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1981 40),(R (R Z6726 u68 68) u108 108),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R u127 Z3063 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5606,Z1023,Z1023⟩,⟨(R Z2104 u42 42),(R Z6789 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3124⟩,⟨⟨(R u15 Z308 15),Z4644,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),(R Z5990 u68 68),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2358,(R Z6987 u108 108),Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z557 79),(R Z4976 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z6318,Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z7444,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3538⟩,⟨⟨(R u15 Z728 15),(R (R Z5328 u86 86) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6570,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2889 88),(R (R Z7788 u108 108) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1093 18),(R (R Z5721 u38 38) u102 102),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u106 Z2182 106),(R Z6825 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3194⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨Z1364,(R Z6024 u68 68),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7057,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5025 u38 38) u102 102),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1510,Z6418,Z1510,Z1510⟩,⟨(R u49 Z2701 49),Z7584,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3595⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),Z6660,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2965,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5795 u38 38) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2238 u108 108),(R Z6854 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3217⟩,⟨⟨(R u65 Z447 65),Z4855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,Z6106,Z1397,Z1397⟩,⟨(R u49 Z2509 49),Z7116,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3376⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6484 u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2775,(R Z7649 u116 116),Z2775,Z2775⟩,Z3666⟩,⟨⟨(R u15 Z768 15),(R (R Z5476 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1838 36),Z6696,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3018,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4544,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u17 17),Z5826,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2314,Z6899,Z2314,Z2314⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z506 u90 90),Z4917,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1438 84),Z6168,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2534 113),(R Z7396 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨Z708,(R (R Z5157 u38 38) u102 102),Z708,Z708⟩,⟨(R Z1628 u24 24),Z6530,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2824 63),(R Z7723 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3774⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z5539 u90 90),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R Z2025 u104 104),(R Z6730 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3086,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4290 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u17 17),(R (R Z5623 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2112 106),(R Z6806 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3139 63)⟩,⟨⟨(R u15 Z317 15),Z4698,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1303 18),(R Z5998 u68 68),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2378,Z6992,Z2378,Z2378⟩,(R u63 Z3265 63)⟩,⟨⟨Z579,Z4988,Z579,Z579⟩,⟨Z1497,(R Z6332 u108 108),Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R (R Z7480 u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨(R u15 Z735 15),(R (R Z5334 u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),(R Z6590 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2920 49),(R Z7849 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4406 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5728,Z1129,Z1129⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6830 u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3199⟩,⟨⟨(R u88 Z382 88),(R (R Z4785 u86 86) u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1371,Z6044,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7079 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z5032,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1514,(R Z6432 u108 108),Z1514,Z1514⟩,⟨(R u113 Z2727 113),(R Z7592 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1826 36),Z6672,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2980,Z4006⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4500,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R (R Z5805 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2248,(R (R (R Z6875 u68 68) u108 108) u116 116),Z2248,Z2248⟩,Z3221⟩,⟨⟨Z459,(R (R Z4871 u38 38) u102 102),Z459,Z459⟩,⟨Z1404,Z6128,Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R Z7125 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3412⟩,⟨⟨Z688,(R Z5087 u86 86),Z688,Z688⟩,⟨(R (R Z1552 u86 86) u90 90),Z6494,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2779 u38 38),(R (R Z7679 u108 108) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3704⟩,⟨⟨(R u79 Z788 79),(R (R Z5480 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,(R Z6708 u116 116),Z1911,Z1911⟩,(R u127 Z3045 127),Z4076⟩⟩,⟨⟨⟨Z268,(R (R Z4600 u38 38) u102 102),Z268,Z268⟩,⟨(R Z1282 u90 90),Z5862,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6935,Z2328,Z2328⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z518 15),(R Z4939 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z6252,Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z7423,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨Z714,(R (R Z5162 u38 38) u102 102),Z714,Z714⟩,⟨(R u88 Z1643 88),Z6540,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2840 127),(R Z7727 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨Z917,(R (R (R Z5553 u38 38) u90 90) u102 102),Z917,Z917⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6737 u68 68),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,Z3094,(R (R Z4154 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4302 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R (R Z5676 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2168 106),(R (R Z6815 u68 68) u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 Z331 79),Z4716,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R (R Z6011 u68 68) u108 108),Z1307,Z1307⟩,⟨(R u106 Z2386 106),(R Z7006 u116 116),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3269 63)⟩,⟨⟨Z585,Z5006,Z585,Z585⟩,⟨Z1502,Z6344,Z1502,Z1502⟩,⟨(R u113 Z2633 113),Z7488,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3574⟩,⟨⟨(R u79 Z743 79),(R (R Z5339 u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z6612 u108 108),Z1809,Z1809⟩,(R u113 Z2940 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4419 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),Z5747,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,(R Z6837 u68 68),Z2191,Z2191⟩,Z3203⟩,⟨⟨(R u1 Z414 1),(R (R Z4804 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z6066,Z1387,Z1387⟩,⟨(R u40 Z2468 40),Z7096,(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3316⟩,⟨⟨(R u15 Z630 15),Z5049,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1518,Z6444,Z1518,Z1518⟩,⟨(R u113 Z2738 113),Z7629,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨(R u15 Z760 15),(R Z5404 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z6679 u108 108) u116 116),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R Z2990 u42 42),Z4018⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4510,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),(R (R Z5809 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2252,(R Z6880 u68 68),Z2252,Z2252⟩,Z3225⟩,⟨⟨(R Z481 u42 42),(R (R Z4875 u38 38) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,Z6140,Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R Z7165 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3432⟩,⟨⟨Z692,(R (R (R Z5106 u38 38) u90 90) u102 102),Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6512,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7684,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3742⟩,⟨⟨(R u79 Z792 79),(R Z5518 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1920 u102 102),(R Z6719 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3056 127),Z4098⟩⟩,⟨⟨⟨Z284,(R (R Z4608 u38 38) u102 102),Z284,Z284⟩,⟨Z1287,(R Z5954 u68 68),Z1287,Z1287⟩,⟨Z2342,Z6945,Z2342,Z2342⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z539 79),(R Z4948 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,(R Z6276 u108 108),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z7431 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨Z718,Z5179,Z718,Z718⟩,⟨(R u88 Z1650 88),(R Z6552 u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2849 127),Z7732,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u40 Z2039 40),(R (R Z6745 u68 68) u116 116),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3101,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4259 u86 86) u90 90),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z969,(R (R Z5599 u38 38) u102 102),Z969,Z969⟩,⟨(R u40 Z2050 40),(R Z6783 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4628,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1294,(R Z5970 u68 68),Z1294,Z1294⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4970 u38 38) u90 90) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z6304,Z1481,Z1481⟩,⟨(R u49 Z2549 49),(R Z7441 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3528⟩,⟨⟨Z723,(R Z5315 u86 86),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6564,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R Z7761 u108 108),Z2860,Z2860⟩,Z3860⟩⟩,⟨⟨⟨Z35,(R (R Z4336 u38 38) u102 102),Z35,Z35⟩,⟨(R u18 Z1082 18),(R (R Z5717 u38 38) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u106 Z2179 106),(R Z6821 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4742 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R (R Z6019 u68 68) u116 116),Z1355,Z1355⟩,⟨Z2401,(R Z7034 u116 116),Z2401,Z2401⟩,(R u63 Z3274 63)⟩,⟨⟨Z594,(R (R Z5021 u38 38) u102 102),Z594,Z594⟩,⟨Z1507,Z6410,Z1507,Z1507⟩,⟨(R u36 Z2661 36),Z7576,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z6628,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2955 113),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4456,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5792 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2231,(R Z6846 u68 68),Z2231,Z2231⟩,Z3213⟩,⟨⟨(R u65 Z440 65),(R Z4825 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6090 u116 116),Z1393,Z1393⟩,⟨(R Z2503 u108 108),Z7107,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3326⟩,⟨⟨(R u79 Z648 79),(R (R Z5074 u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R Z6474 u108 108),Z1536,Z1536⟩,⟨Z2750,Z7641,Z2750,Z2750⟩,Z3639⟩,⟨⟨(R u15 Z765 15),(R Z5417 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6688 u108 108),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,(R u106 Z3005 106),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R (R Z5814 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,(R u63 Z3232 63)⟩,⟨⟨(R u106 Z498 106),Z4910,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1429 84),(R Z6158 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2531 113),Z7320,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨Z705,(R (R Z5139 u38 38) u102 102),Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6522 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R Z7694 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3765⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R Z6727 u68 68),Z2015,Z2015⟩,Z3068,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4267 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5619 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R (R Z6790 u68 68) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 Z309 15),Z4680,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,(R Z5992 u68 68),Z1298,Z1298⟩,⟨Z2364,(R Z6989 u116 116),Z2364,Z2364⟩,(R u127 Z3261 127)⟩,⟨⟨Z562,(R Z4977 u90 90),Z562,Z562⟩,⟨Z1494,Z6320,Z1494,Z1494⟩,⟨(R u113 Z2573 113),(R Z7450 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3539⟩,⟨⟨(R u15 Z731 15),(R (R Z5329 u86 86) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6582 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u88 Z2900 88),(R Z7794 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3866⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1094 18),(R (R Z5722 u38 38) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6826 u68 68) u116 116),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3195⟩,⟨⟨(R u40 Z357 40),(R (R Z4759 u38 38) u102 102),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1366,(R Z6026 u68 68),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7069,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z614 u108 108),(R (R Z5026 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1511,Z6420,Z1511,Z1511⟩,⟨(R u49 Z2706 49),(R Z7585 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3596⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1822 36),(R Z6662 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2969,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4470,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5802 u38 38) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2240 u108 108),(R (R Z6858 u68 68) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3218⟩,⟨⟨(R u65 Z449 65),Z4858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,Z6112,Z1398,Z1398⟩,⟨(R u49 Z2510 49),Z7117,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3378⟩,⟨⟨Z669,(R Z5083 u86 86),Z669,Z669⟩,⟨(R Z1549 u90 90),Z6488,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2776 u38 38),Z7650,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3670⟩,⟨⟨(R u79 Z785 79),(R (R Z5477 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,(R Z6702 u116 116),Z1885,Z1885⟩,(R u63 Z3024 63),(R Z4068 u90 90)⟩⟩,⟨⟨⟨Z247,Z4550,Z247,Z247⟩,⟨(R Z1260 u17 17),Z5832,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2318,Z6921,Z2318,Z2318⟩,(R u63 Z3241 63)⟩,⟨⟨Z512,Z4919,Z512,Z512⟩,⟨Z1439,Z6242,Z1439,Z1439⟩,⟨(R u113 Z2535 113),Z7411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨Z709,(R (R Z5159 u38 38) u102 102),Z709,Z709⟩,⟨Z1629,Z6534,Z1629,Z1629⟩,⟨(R u63 Z2826 63),(R (R Z7724 u108 108) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5540 u90 90),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R Z2027 u104 104),(R Z6733 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3087,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,(R (R Z5654 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u106 Z2116 106),(R Z6807 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z318 15),Z4704,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,(R Z6000 u68 68),Z1304,Z1304⟩,⟨(R u106 Z2380 106),(R Z6996 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3266 63)⟩,⟨⟨Z580,Z4989,Z580,Z580⟩,⟨Z1499,Z6336,Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z7481 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3563⟩,⟨⟨(R u15 Z737 15),(R (R Z5335 u86 86) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6596,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),(R Z7850 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4408 u90 90),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1141,Z5739,Z1141,Z1141⟩,⟨(R u106 Z2187 106),(R (R Z6834 u68 68) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3200⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,Z6052,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7080,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨Z618,Z5034,Z618,Z618⟩,⟨Z1515,Z6436,Z1515,Z1515⟩,⟨(R u113 Z2731 113),(R Z7594 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1827 36),(R Z6674 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2983,Z4008⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5806 u38 38) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2249,(R (R Z6876 u68 68) u108 108),Z2249,Z2249⟩,Z3222⟩,⟨⟨Z462,(R (R Z4872 u38 38) u102 102),Z462,Z462⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨(R u49 Z2518 49),Z7127,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩,⟨⟨Z689,(R (R Z5093 u38 38) u102 102),Z689,Z689⟩,⟨Z1553,Z6496,Z1553,Z1553⟩,⟨Z2781,(R Z7680 u108 108),Z2781,Z2781⟩,Z3719⟩,⟨⟨(R u79 Z789 79),(R Z5509 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,Z6712,Z1912,Z1912⟩,(R u127 Z3049 127),(R (R Z4086 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4604 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),Z5863,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,(R Z6941 u108 108),Z2329,Z2329⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z519 15),(R Z4941 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z6254,Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z7424,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨Z715,(R (R Z5163 u38 38) u102 102),Z715,Z715⟩,⟨Z1645,Z6546,Z1645,Z1645⟩,⟨(R u127 Z2841 127),Z7729,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨Z934,(R (R (R Z5554 u38 38) u90 90) u102 102),Z934,Z934⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6739 u68 68),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z3095,(R (R Z4155 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4306 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R (R Z5677 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2169 106),(R Z6817 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 Z335 79),Z4720,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1308 18),(R (R Z6012 u68 68) u108 108),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2387 106),(R Z7027 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3270 63)⟩,⟨⟨Z588,Z5008,Z588,Z588⟩,⟨Z1503,Z6404,Z1503,Z1503⟩,⟨(R u113 Z2634 113),Z7567,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u79 Z744 79),(R Z5340 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,Z6616,Z1810,Z1810⟩,(R u113 Z2946 113),Z3883⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨(R u88 Z1158 88),Z5749,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2193,(R Z6839 u68 68),Z2193,Z2193⟩,Z3208⟩,⟨⟨(R u1 Z415 1),(R Z4815 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z6072,Z1388,Z1388⟩,⟨(R u40 Z2469 40),(R Z7102 u108 108),(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3317⟩,⟨⟨(R u15 Z634 15),Z5051,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,Z6448,Z1519,Z1519⟩,⟨(R u113 Z2739 113),(R Z7631 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R u15 Z761 15),(R Z5406 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z6680 u108 108) u116 116),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,Z2992,Z4034⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4518 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5810 u38 38) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u36 Z2259 36),(R (R Z6881 u68 68) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3226⟩,⟨⟨(R Z483 u42 42),Z4879,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1425 84),Z6148,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2527 113),(R Z7166 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3433⟩,⟨⟨Z694,(R Z5111 u90 90),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6514 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7685 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3747⟩,⟨⟨(R u79 Z793 79),(R Z5519 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1922 u102 102),(R Z6720 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3057 127),Z4100⟩⟩,⟨⟨⟨(R Z294 u86 86),(R (R Z4610 u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R Z5958 u68 68),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2343,Z6959,Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z543 79),(R Z4950 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R Z6282 u116 116),Z1471,Z1471⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7432,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3500⟩,⟨⟨Z719,Z5189,Z719,Z719⟩,⟨Z1655,Z6556,Z1655,Z1655⟩,⟨(R u127 Z2850 127),(R Z7736 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2040 40),(R Z6746 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3110,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4262 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5604,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,(R Z6784 u68 68),Z2083,Z2083⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4636,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1295,(R Z5978 u68 68),Z1295,Z1295⟩,⟨Z2351,Z6980,Z2351,Z2351⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z555 79),(R Z4973 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7442,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3531⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6566,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u40 Z2871 40),(R Z7763 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1083 18),(R (R Z5719 u38 38) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u106 Z2180 106),(R Z6823 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z346 79),Z4745,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1361,(R (R Z6020 u68 68) u116 116),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7035 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z603,(R (R Z5023 u38 38) u102 102),Z603,Z603⟩,⟨Z1508,Z6412,Z1508,Z1508⟩,⟨(R u36 Z2664 36),Z7577,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3593⟩,⟨⟨(R u79 Z749 79),(R Z5369 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R Z6654 u108 108),Z1817,Z1817⟩,(R u113 Z2956 113),(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5793 u38 38) u102 102),Z1181,Z1181⟩,⟨(R Z2236 u108 108),(R (R Z6851 u68 68) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3214⟩,⟨⟨(R u65 Z441 65),(R (R Z4850 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z6092 u116 116),Z1394,Z1394⟩,⟨(R Z2504 u104 104),Z7114,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3327⟩,⟨⟨(R u79 Z657 79),(R Z5076 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R Z6476 u108 108),Z1542,Z1542⟩,⟨Z2753,Z7642,Z2753,Z2753⟩,Z3641⟩,⟨⟨(R u15 Z766 15),(R Z5430 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6690 u116 116),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,(R u106 Z3008 106),(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4538,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5815 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2300,Z6890,Z2300,Z2300⟩,(R u63 Z3233 63)⟩,⟨⟨(R u106 Z500 106),(R (R Z4912 u38 38) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1430,(R Z6160 u116 116),Z1430,Z1430⟩,⟨(R u113 Z2532 113),Z7321,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨Z1606,(R Z6524 u116 116),Z1606,Z1606⟩,⟨(R u63 Z2815 63),Z7695,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3767⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,(R (R Z6728 u68 68) u116 116),Z2022,Z2022⟩,Z3071,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4270 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5621 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z2108 u42 42),(R Z6791 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 Z314 15),Z4688,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1299 18),(R Z5994 u68 68),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6990,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3262 127)⟩,⟨⟨Z565,Z4980,Z565,Z565⟩,⟨Z1495,Z6328,Z1495,Z1495⟩,⟨(R u113 Z2575 113),Z7451,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3540⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z6584 u108 108),Z1712,Z1712⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7846 u108 108) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4398 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1095 18),(R (R Z5723 u38 38) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6827 u68 68),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3196⟩,⟨⟨(R u40 Z366 40),Z4764,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,(R Z6028 u68 68),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7070,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z5027 u38 38) u102 102),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1512,Z6428,Z1512,Z1512⟩,⟨(R u49 Z2707 49),Z7587,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6664 u116 116),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,Z2972,Z3998⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4478 u38 38) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u88 Z1216 88),(R (R Z5803 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2241,(R Z6862 u68 68),Z2241,Z2241⟩,Z3219⟩,⟨⟨(R u65 Z450 65),(R (R Z4868 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,Z6118,Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z7123 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3380⟩,⟨⟨Z671,(R Z5084 u86 86),Z671,Z671⟩,⟨(R Z1550 u86 86),Z6490,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2777 u38 38),(R Z7657 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z786 79),(R (R Z5478 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z6704 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3025 63),Z4072⟩⟩,⟨⟨⟨Z250,(R (R Z4590 u38 38) u102 102),Z250,Z250⟩,⟨Z1273,Z5833,Z1273,Z1273⟩,⟨Z2319,Z6933,Z2319,Z2319⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z513 15),Z4920,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u84 Z1440 84),Z6244,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2536 113),Z7412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨Z711,(R (R Z5160 u38 38) u102 102),Z711,Z711⟩,⟨(R Z1630 u24 24),Z6536,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),(R Z7725 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5541 u90 90),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z2028 u104 104),(R Z6735 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3091,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4298 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,Z5659,Z1065,Z1065⟩,⟨Z2135,(R Z6808 u68 68),Z2135,Z2135⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z320 15),Z4706,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1305 18),(R Z6008 u68 68),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2381 106),(R Z6998 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3267 63)⟩,⟨⟨Z581,(R (R Z4993 u38 38) u102 102),Z581,Z581⟩,⟨Z1500,(R Z6338 u116 116),Z1500,Z1500⟩,⟨(R u49 Z2609 49),(R Z7483 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3564⟩,⟨⟨(R u15 Z741 15),(R (R Z5336 u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z6600,Z1783,Z1783⟩,⟨(R u49 Z2932 49),(R Z7852 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4410 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),Z5741,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6835 u68 68),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3201⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4791 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨Z2454,Z7081,Z2454,Z2454⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z621 15),Z5042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z6438 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2732 113),(R Z7602 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3617⟩,⟨⟨Z758,(R (R (R Z5389 u38 38) u86 86) u102 102),Z758,Z758⟩,⟨(R u36 Z1828 36),(R Z6676 u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2986 u42 42),(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4506,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5807 u38 38) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u36 Z2250 36),(R (R Z6877 u68 68) u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3223⟩,⟨⟨Z471,(R (R Z4873 u38 38) u102 102),Z471,Z471⟩,⟨Z1407,Z6132,Z1407,Z1407⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7163 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3418⟩,⟨⟨Z690,(R Z5103 u90 90),Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6500,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2790,(R Z7681 u108 108),Z2790,Z2790⟩,Z3724⟩,⟨⟨(R u79 Z790 79),(R Z5510 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1918 u102 102),(R Z6713 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3050 127),(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4606 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1285 u90 90),Z5871,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R Z6943 u116 116),Z2330,Z2330⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1464,Z6256,Z1464,Z1464⟩,⟨Z2541,(R Z7429 u108 108),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z716,(R (R Z5164 u38 38) u102 102),Z716,Z716⟩,⟨(R u88 Z1646 88),Z6548,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2846 127),(R Z7730 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3832⟩,⟨⟨Z935,(R (R (R Z5555 u38 38) u90 90) u102 102),Z935,Z935⟩,⟨(R u40 (R u36 Z2037 36) 40),(R (R Z6743 u68 68) u108 108),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,Z3096,(R (R Z4156 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4308 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),(R (R Z5678 u38 38) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2170 106),(R Z6818 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z340 79),Z4722,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1311,(R Z6014 u68 68),Z1311,Z1311⟩,⟨Z2390,(R (R Z7028 u108 108) u116 116),Z2390,Z2390⟩,(R u63 Z3271 63)⟩,⟨⟨Z589,Z5009,Z589,Z589⟩,⟨Z1504,Z6406,Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R Z7573 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z6618 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2947 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4426,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),Z5750,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R (R Z6843 u68 68) u108 108),Z2212,Z2212⟩,Z3210⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z6080,Z1389,Z1389⟩,⟨Z2477,(R Z7104 u116 116),Z2477,Z2477⟩,Z3319⟩,⟨⟨(R u79 Z645 79),Z5053,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,Z6452,Z1520,Z1520⟩,⟨(R u113 Z2743 113),(R Z7638 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R u15 Z762 15),(R Z5408 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1832 36),(R Z6682 u108 108),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u106 Z2994 106),Z4038⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4520 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R (R Z5811 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u36 Z2260 36),(R (R Z6882 u68 68) u116 116),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3227⟩,⟨⟨(R Z484 u42 42),Z4880,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1426,(R Z6150 u108 108),Z1426,Z1426⟩,⟨(R u113 Z2528 113),Z7169,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3434⟩,⟨⟨Z695,(R Z5114 u90 90),Z695,Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6516 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7686 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u79 Z794 79),(R Z5520 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,(R Z6721 u68 68),Z1923,Z1923⟩,(R u127 Z3061 127),Z4104⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4612 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1291,(R Z5960 u68 68),Z1291,Z1291⟩,⟨Z2344,Z6960,Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z4957 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z6288,Z1478,Z1478⟩,⟨(R u49 Z2546 49),Z7433,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨Z720,Z5192,Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6558 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7738 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3849⟩,⟨⟨(R u84 Z949 84),(R Z5562 u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6747 u68 68),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,(R (R Z3118 u108 108) u116 116),Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21494 ok21494)
