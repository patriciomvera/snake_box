import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319756378152) (lf 57349) (lf 57349)) (node (lf 4093992997) (lf 9150666020136072118318) (lf 4093992997) (lf 4093992997)) (node (lf 119311441748167) (lf 6936606350433440595976) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 1044926379995037734) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033271307) (lf 1117024662070427760) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 945860934235734024) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471084095471648) (lf 846753699786424332) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 1062964968028782648) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107210772) (lf 1080977167783411728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953567392) (lf 122608834625572) (lf 12953567392) (lf 12953567392)) (node (lf 136904835915945) (lf 765693303332306964) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227987) (lf 1062968266563715152) (lf 3227987) (lf 3227987))) (node (node (lf 15101075617) (lf 1135039055815114776) (lf 15101075617) (lf 15101075617)) (node (lf 1062970471896088716) (lf 129757338239032) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 882803388063301668) (lf 16577896691) (lf 16577896691)) (lf 102265520603152))) (node (node (node (lf 1597575) (lf 927848737836482614) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 8855365002464456196160) (lf 3154468903) (lf 3154468903)) (node (lf 6510288921) (lf 972852292208590856) (lf 6510288921) (lf 6510288921)) (node (lf 68727329235005) (lf 882798990822244394) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1171471) (lf 819740897712504848) (lf 1171471) (lf 1171471)) (node (lf 66524279021593) (lf 1004396184787566604) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 765688907835981836) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 1044938474622943292) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 927827290380009496) (lf 14698111115) (lf 14698111115)) (node (lf 5302181895) (lf 860280998456541222) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 7969759133148945661972) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 96218610196615) (lf 8265105201110486532124) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 1004421477313478724) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675407239156768868) (lf 103359462211620) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 107212852920344))) (node (node (node (lf 10000343173) (lf 927848738507571264) (lf 10000343173) (lf 10000343173)) (node (lf 7583834159) (lf 9150666037728258162766) (lf 7583834159) (lf 7583834159)) (node (lf 9224371956933029609626) (lf 1062924286098341896) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 972875381952938034) (lf 2056439) (lf 2056439))) (node (node (lf 3422773267) (lf 819750793317302288) (lf 3422773267) (lf 3422773267)) (node (lf 4362575931) (lf 105013292859412) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 7231970430594467725324) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 1044942872669454404) (lf 3178809) (lf 3178809))) (node (node (lf 121508719730829) (lf 1080959575597105176) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047012361) (lf 1004411579963850794) (lf 7047012361) (lf 7047012361)) (node (lf 7584210991) (lf 7969840197942238478356) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 7046766631) (lf 8265069178910537269288) (lf 7046766631) (lf 7046766631)) (node (lf 8929206034056095482002) (lf 1099000917913403462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1044943972181000228) (lf 8121147479) (lf 8121147479)) (lf 136352529055768))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 12550824083) (lf 860268901815189512) (lf 12550824083) (lf 12550824083)) (node (lf 2072797) (lf 945830694042075144) (lf 2072797) (lf 2072797)) (node (lf 8657969249) (lf 972886377069330488) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 1135007169977434128) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 1062954525352886292) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 9002902897670079692812) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 7969939304621831503942) (lf 3293509) (lf 3293509))) (node (node (lf 1564823) (lf 981897974504865816) (lf 1564823) (lf 1564823)) (node (lf 12175328513094792527882) (lf 972882534818578482) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584161873) (lf 8707836061681529323540) (lf 7584161873) (lf 7584161873)) (lf 3441023)) (node (node (lf 127554691580040) (lf 7600923345159537033262) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443449493) (lf 1062972121699680338) (lf 16443449493) (lf 16443449493)) (node (lf 66527500640313) (lf 1062968266563715108) (lf 66527500640313) (lf 66527500640313)) (lf 1134996726765027356)))) (node (node (node (node (lf 155655) (lf 878304193596047406) (lf 155655) (lf 155655)) (node (lf 7315365931) (lf 8855274924974350483510) (lf 7315365931) (lf 7315365931)) (node (lf 8191327264458147414166) (lf 7969624018563054534664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 882798990016839722) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403029131) (lf 92361661284368) (lf 10403029131) (lf 10403029131)) (node (lf 855784546461073558) (lf 990896930509520904) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1013431976714764448) (lf 76971182948364) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424537) (lf 1098997064119550008) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 1080981565829988368) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 14965932068) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 81369229459476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359063) (lf 8707854113463434182744) (lf 3359063) (lf 3359063))) (node (node (lf 417827) (lf 6715398554930970476572) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 1004410481660166204) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 103358120001572) (lf 16577880275) (lf 16577880275)) (lf 107215269134352))) (node (node (node (lf 1597587) (lf 1080971125167358006) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 8855446067257749012544) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711885015) (lf 765686707202113544) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 891806190077001770) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222795) (lf 1080949679992307728) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 1004410478438940684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 6936777489418304241676) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8707809062073997606972) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 1116978477548142616) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 1004411579695415334) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 8117369114535909539860) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 127005875364007) (lf 6862972514117985091624) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 1062972120760156228) (lf 7583965201) (lf 7583965201)) (node (lf 16980549875) (lf 1062952873400696868) (lf 16980549875) (lf 16980549875)) (lf 107214597963800))) (node (node (node (lf 13221666949) (lf 1080969471201902627) (lf 13221666949) (lf 13221666949)) (node (lf 925737) (lf 9298140915524447191126) (lf 925737) (lf 925737)) (node (lf 53332555816989) (lf 8560136001704948105224) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 882808885621522488) (lf 2023647) (lf 2023647))) (node (node (lf 12013707411) (lf 963865983540641808) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 1004400583371014164) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 7969840193544191967244) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 8560262135479863541828) (lf 3391803) (lf 3391803))) (node (node (lf 221199) (lf 1008906378532012056) (lf 221199) (lf 221199)) (node (lf 7047159877) (lf 1004421475568648234) (lf 7047159877) (lf 7047159877)) (node (lf 16175194343) (lf 891794095449096212) (lf 16175194343) (lf 16175194343)) (lf 3506553)) (node (node (lf 2751766537) (lf 9150666016837537234984) (lf 2751766537) (lf 2751766537)) (node (lf 14564352149) (lf 1044957722653294666) (lf 14564352149) (lf 14564352149)) (node (lf 16712130791) (lf 972888576092618788) (lf 16712130791) (lf 16712130791)) (lf 878297595318222876))) (node (node (node (lf 1677795335) (lf 1117010368419266646) (lf 1677795335) (lf 1677795335)) (node (lf 8929061901273685835922) (lf 1004393985495842824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 8707836055084459556872) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1098987168514752568) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 1080966172666970128) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 105014500835364) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 972854491232206860) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 8707854103567829532742) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 1135020364117164056) (lf 1318945) (lf 1318945)) (node (lf 15906463941) (lf 1099000916571226162) (lf 15906463941) (lf 15906463941)) (node (lf 132507124990184) (lf 972868784883023908) (lf 132507124990184) (lf 132507124990184)) (lf 107212852977692)) (node (node (lf 102816082649227) (lf 8855301942174068244526) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443285653) (lf 1044957723592818776) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554793) (lf 1099008059235991588) (lf 136905775554793) (lf 136905775554793)) (lf 878301994170105896)))) (node (node (node (node (lf 1106053) (lf 1008901984982138926) (lf 1106053) (lf 1106053)) (node (lf 892965) (lf 8855364996966898057270) (lf 892965) (lf 892965)) (node (lf 1777753) (lf 6272559592575707807752) (lf 1777753) (lf 1777753)) (node (lf 16846250203) (lf 1062942977796014122) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476885643) (lf 105557411430416) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 1098983321566609416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1098955282677268492) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 8117450201319434911804) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 1080987063388209168) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 122610042732580) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1062930883167944724) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359067)) (node (node (lf 10773348921001831055364) (lf 8855220867485170778140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 999912930287337614) (lf 1004423675799896124) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 115454224302116) (lf 16309182643) (lf 16309182643)) (lf 119859854393360))) (node (node (node (lf 4630585349) (lf 963877535123947578) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 9150548944137946316878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 765686708812726280) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 1062942977796210730) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 44531361882121) (lf 837761893560287248) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399583387) (lf 1004418175020449804) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 891789696731381772) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 9003074060844199149628) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736230924) (lf 981877083783626776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973270597) (lf 1004423674323501094) (lf 5973270597) (lf 5973270597)) (node (lf 16175177963) (lf 945837291111645204) (lf 16175177963) (lf 16175177963)) (lf 3260781)) (node (node (lf 8486322021408760414342) (lf 8855220874082240544808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 108864469598278) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582645) (lf 972885277557686308) (lf 16980582645) (lf 16980582645)) (lf 117658683621400))) (node (node (node (lf 4764803079) (lf 1116999922857476160) (lf 4764803079) (lf 4764803079)) (node (lf 4362412049) (lf 9150666042126304673878) (lf 4362412049) (lf 4362412049)) (node (lf 14832853149) (lf 7969876220142187741192) (lf 14832853149) (lf 14832853149)) (node (lf 1126035162746568894) (lf 1062952873400696888) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 15944596496403) (lf 1116988373152940048) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311901) (lf 1004410478975811604) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 7969876222341210996748) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 7748542346939895201862) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 1116994970222805016) (lf 1319055) (lf 1319055)) (node (lf 5973352457) (lf 1062954526829281322) (lf 5973352457) (lf 5973352457)) (node (lf 16040943791) (lf 9002902902068126203924) (lf 16040943791) (lf 16040943791)) (lf 3375485)) (node (node (lf 57727112224777) (lf 8264961095818015064110) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443400389) (lf 118760074313808) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 120952453726244) (lf 16577880247) (lf 16577880247)) (lf 878307490923020316))) (node (node (node (lf 2751668233) (lf 1080983770423492698) (lf 2751668233) (lf 2751668233)) (node (lf 16443220117) (lf 122604673761288) (lf 16443220117) (lf 16443220117)) (node (lf 1843423) (lf 666609714423037964) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1062960569982206008) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 963875879145439248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 105015306240036) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 1098955282677628940) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 1062960569982255178) (lf 3260747) (lf 3260747))) (node (node (lf 6509830173) (lf 1135024762163740696) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 122608834625592) (lf 15906611397) (lf 15906611397)) (node (lf 1990771) (lf 882798990016725028) (lf 1990771) (lf 1990771)) (lf 89620666875920)) (node (node (lf 1053944579064422562) (lf 9150512897748741242926) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1098997070428668052) (lf 1044957723861254236) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1121531563521933528) (lf 91264834273318) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 927848736896958504)))) (node (node (node (node (lf 1597573) (lf 1116988376039227438) (lf 1597573) (lf 1597573)) (node (lf 4093943821) (lf 9298239977124063477814) (lf 4093943821) (lf 4093943821)) (node (lf 8120901719) (lf 846751500763168776) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 7969840210036866383914) (lf 2072701) (lf 2072701))) (node (node (lf 1946296333) (lf 136347495104528) (lf 1946296333) (lf 1946296333)) (node (lf 66524279136281) (lf 122604942032908) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 765688906225369100) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 8117459208518689669180) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 1135039055815114768) (lf 14698127515) (lf 14698127515)) (node (lf 1876165) (lf 129755190755364) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 7969741118750436147220) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 88859811120685952419553314) (lf 8043708243428550230044) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6510223439) (lf 1004413780731969604) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867109) (lf 134148203675684) (lf 68727597867109) (lf 68727597867109)) (lf 131954482479120))) (node (node (node (lf 2483200005) (lf 1080971125435793466) (lf 2483200005) (lf 2483200005)) (node (lf 385041) (lf 9298140911126400680014) (lf 385041) (lf 385041)) (node (lf 104576584825608357357961242) (lf 882780298319167496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 8707854088174666743850) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1204243) (lf 1008898681950502928) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1044957718492545036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 972854491232010252) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638229) (lf 864786790262095896) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047094343) (lf 122606955462698) (lf 7047094343) (lf 7047094343)) (node (lf 16980484325) (lf 1098959680723943444) (lf 16980484325) (lf 16980484325)) (lf 3178869)) (node (node (lf 31338833174565) (lf 8855274917277769089064) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 1004421477447696454) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 108857020432420) (lf 16980549861) (lf 16980549861)) (lf 123156241842200))) (node (node (node (lf 11208302727) (lf 1008919579315667022) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158002606098) (lf 9150666047623862812768) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101304989) (lf 7969885227341442498568) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 1044942872669356088) (lf 8658067521) (lf 8658067521))) (node (node (lf 1243008891927830532) (lf 927841584031383568) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 139101174472891) (lf 122605479264276) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 7748524300655548481548) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 972886377069412422) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 1080969471201902616) (lf 1269903) (lf 1269903)) (node (lf 12101532535098593296392) (lf 1004410480989077554) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 8855513644349823500462) (lf 1062930883168305172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539325)) (node (node (lf 128104447402121) (lf 7600896323561772761134) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443482329) (lf 129757338239056) (lf 16443482329) (lf 16443482329)) (node (lf 66528440295481) (lf 972892974139195428) (lf 66528440295481) (lf 66528440295481)) (lf 1008895937198424092))) (node (node (node (lf 92368171745412) (lf 1080987068958376032) (lf 92368171745412) (lf 92368171745412)) (node (lf 16376021140) (lf 1004411577682149384) (lf 16376021140) (lf 16376021140)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 127550328799288) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 1116998268757737488) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575929) (lf 105015977410596) (lf 4362575929) (lf 4362575929)) (node (lf 8121032745) (lf 9002983962463372509196) (lf 8121032745) (lf 8121032745)) (node (lf 3440975) (lf 972892974139195472) (lf 3440975) (lf 3440975))) (node (node (lf 6509830161) (lf 1080987063388209176) (lf 6509830161) (lf 6509830161)) (node (lf 129757137682628) (lf 122609640030264) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679219) (lf 990885382684229668) (lf 7852679219) (lf 7852679219)) (lf 95668450738192)) (node (node (lf 352293) (lf 8265123225404600696878) (lf 352293) (lf 352293)) (node (lf 48934106587207) (lf 1099008066416705644) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905574121688) (lf 7305757421183091310630) (lf 136905574121688) (lf 136905574121688)) (lf 1080956280485314600))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 2885984269) (lf 9298239972726016966702) (lf 2885984269) (lf 2885984269)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615675) (lf 7969939287029645459494) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033385995) (lf 1135039060579942512) (lf 5033385995) (lf 5033385995)) (node (lf 93696104730989123407855638) (lf 1004418174752014344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471083827036192) (lf 882782497342259212) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293461) (lf 990910671452045368) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210760) (lf 1117005965339246608) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1597507) (lf 111063492804644) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 81367618846740) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277139) (lf 1099008059235991632) (lf 3277139) (lf 3277139))) (node (node (lf 123158188531868) (lf 1135043453861691416) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535523139655) (lf 134153237332024) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 891810587452260388) (lf 16846332147) (lf 16846332147)) (lf 102259078152208))) (node (node (node (lf 1204363) (lf 981891933365026870) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 8265105220901695832128) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769369) (lf 1044909887320260616) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658419804) (lf 7969876238833885413418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3154255887) (lf 864776894657298448) (lf 3154255887) (lf 3154255887)) (node (lf 11511056563710617518104) (lf 1004400582834143244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925351) (lf 7969759128750899150860) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1062952873400860732) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 981870486713761816) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 1004400584578973734) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 8117333085738890510356) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 127005338443943) (lf 9298122869240100470812) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 1004423676336767044) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 972880879511109668) (lf 139104933028083) (lf 139104933028083)) (lf 107213658325016))) (node (node (node (lf 13221568645) (lf 981891934036115520) (lf 13221568645) (lf 13221568645)) (node (lf 7583686673) (lf 8265123247394833252438) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956382669815962) (lf 7231970428395444469768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7969840214434912895026) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 837765192095219728) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 122605478903828) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 7305757406889440149516) (lf 7315693605) (lf 7315693605)) (node (lf 3211577) (lf 1062957271447371844) (lf 3211577) (lf 3211577))) (node (node (lf 8117288054694580748428) (lf 1116988373152940056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973352517) (lf 105014769614890) (lf 5973352517) (lf 5973352517)) (node (lf 7449960495) (lf 8117414150532183326740) (lf 7449960495) (lf 7449960495)) (lf 3375481)) (node (node (lf 31338833174537) (lf 8855364989270316662824) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832836819) (lf 122609103142986) (lf 14832836819) (lf 14832836819)) (node (lf 8121147447) (lf 1062958370958917668) (lf 8121147447) (lf 8121147447)) (lf 138551552344088))) (node (node (node (lf 13355901063) (lf 1008923977362178134) (lf 13355901063) (lf 13355901063)) (node (lf 16308986035) (lf 1004384089891045384) (lf 16308986035) (lf 16308986035)) (node (lf 1810589) (lf 972852292208951304) (lf 1810589) (lf 1810589)) (node (lf 8657838145) (lf 990900775847247928) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 864793387331960848) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 1062972117538930708) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 909804095912099852) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 8117513257211776352326) (lf 3342661) (lf 3342661))) (node (node (lf 1826967) (lf 1008919572671741976) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 1004421476105519154) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991999184976) (lf 91263223513124) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473791)) (node (node (lf 15570641032) (lf 7896071250339426730030) (lf 15570641032) (lf 15570641032)) (node (lf 16443482309) (lf 1098993770618060882) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950943320) (lf 1098997064119549988) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 1135014318951071772)))) (node (node (node (node (lf 155659) (lf 864786796906020910) (lf 155659) (lf 155659)) (node (lf 7315218445) (lf 9150422830154240180278) (lf 7315218445) (lf 7315218445)) (node (lf 9076798002144061571222) (lf 8559919828922833928200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 93463857528874) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476770955) (lf 95660598820880) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161190) (lf 1004423672310235144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709958095008) (lf 972854491231846412) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473689) (lf 1062970465587003448) (lf 3473689) (lf 3473689))) (node (node (lf 6107144219) (lf 1117010363385823248) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 115461539381284) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 945837291111481364) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424599) (lf 9003074076237361938520) (lf 3424599) (lf 3424599))) (node (node (lf 1368227) (lf 7084333436405832597532) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 1004411581171810364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 108856349229092) (lf 16577880243) (lf 16577880243)) (lf 113260637044752))) (node (node (node (lf 7158066364012550996100) (lf 1116999922186387510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 9150593972437638709312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136904298930391) (lf 6936741458422261956616) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792886373586534460) (lf 7969885246033140170794) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11745222791) (lf 1116978477548142608) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 1004411577950584844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 7969795157547918180364) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8117540273311982485564) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569877) (lf 1134992876326060056) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 1004413778718703654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 891794094777892884) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 6715398561535624495238) (lf 7084333443002902364200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 1098986074036666436) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549875) (lf 1098981670956531748) (lf 16980549875) (lf 16980549875)) (lf 107214866432024))) (node (node (node (lf 1105927) (lf 1080969474624847936) (lf 1105927) (lf 1105927)) (node (lf 532497) (lf 8855446079352376918102) (lf 532497) (lf 532497)) (node (lf 68725718605853) (lf 8707709954294892953608) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 909830483788398648) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 981880382318559248) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 122605479067668) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 8560136003903971360780) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 8707836088069808390212) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614215221262) (lf 1080963973643681816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973254153) (lf 1004423674591936554) (lf 5973254153) (lf 5973254153)) (node (lf 16175194319) (lf 7748524305053594992660) (lf 16175194319) (lf 16175194319)) (lf 3539321)) (node (node (lf 7046766629) (lf 9298239969427482083368) (lf 7046766629) (lf 7046766629)) (node (lf 14832787653) (lf 1062972121162809418) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1062960569982205988) (lf 16712130775) (lf 16712130775)) (lf 878301993364799516))) (node (node (node (lf 22541666230281) (lf 1135024766928781398) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685041813) (lf 1004396184519131144) (lf 12685041813) (lf 12685041813)) (node (lf 778331) (lf 8707908112678497615880) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 111056043720760) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 1116994970222805008) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 122606686879780) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 990868890010124300) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 8707908146763358076998) (lf 3375433) (lf 3375433))) (node (node (lf 2214830105) (lf 1008923970718318616) (lf 2214830105) (lf 2214830105)) (node (lf 13624713357) (lf 107764957872184) (lf 13624713357) (lf 13624713357)) (node (lf 16175186156) (lf 1062940778772611108) (lf 16175186156) (lf 16175186156)) (lf 107214597963811)) (node (node (lf 129205167055019) (lf 9150449847353957941294) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269854691524) (lf 1062968272133914712) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 136905775554777) (lf 6936741474914936373286) (lf 136905775554777) (lf 136905775554777)) (lf 837761900606865448)))) (node (node (node (node (lf 1138821) (lf 1008913530592428078) (lf 1138821) (lf 1138821)) (node (lf 499725) (lf 8855446061760190873654) (lf 499725) (lf 499725)) (node (lf 6510288983) (lf 8707529810309797806088) (lf 6510288983) (lf 6510288983)) (node (lf 16846250171) (lf 7231970447087142141994) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624500363) (lf 117653515730960) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 1099000913752653832) (lf 35737953558553) (lf 35737953558553)) (node (lf 827459) (lf 6936723446222775697420) (lf 827459) (lf 827459)) (node (lf 3391773) (lf 8560172059089269456956) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 1117015860944044048) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 120959097602084) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465768) (lf 1098959680723779604) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3318163)) (node (node (lf 1368103) (lf 9150368772665060474908) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 1062954528037240892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 118753161838628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 123156241842192))) (node (node (node (lf 1409392645) (lf 981891933633462330) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 8560054936911655288840) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054703836) (lf 7969939289228668715050) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5435957261) (lf 864783491727163408) (lf 5435957261) (lf 5435957261)) (node (lf 138001394393259) (lf 972882532268441612) (lf 138001394393259) (lf 138001394393259)) (node (lf 1597603) (lf 909804095509299212) (lf 1597603) (lf 1597603)) (node (lf 3195187) (lf 891820483728162884) (lf 3195187) (lf 3195187))) (node (node (lf 86322065875085) (lf 1008898681950502936) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047012421) (lf 1044957720237375526) (lf 7047012421) (lf 7047012421)) (node (lf 16980484331) (lf 972858889278521364) (lf 16980484331) (lf 16980484331)) (lf 3285391)) (node (node (lf 8486322024707295297670) (lf 9150368779262130241576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 122608834707526) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 1044942872669356068) (lf 16712114405) (lf 16712114405)) (lf 117660831105048))) (node (node (node (lf 4765048839) (lf 1135014321366990912) (lf 4765048839) (lf 4765048839)) (node (lf 7583637521) (lf 9150593986731289870426) (lf 7583637521) (lf 7583637521)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 891820483057057848) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243008891927830546) (lf 1135002771930857488) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8389107741) (lf 891817739512496148) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 8707745985290935238668) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 7969903275824812474438) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 963875879145439256) (lf 1564833) (lf 1564833)) (node (lf 7047094281) (lf 1062972119015325738) (lf 7047094281) (lf 7047094281)) (node (lf 16040911055) (lf 909808493958610964) (lf 16040911055) (lf 16040911055)) (lf 3391869)) (node (node (lf 3825541129) (lf 8855256906177794457646) (lf 3825541129) (lf 3825541129)) (node (lf 14161584277) (lf 122610042732624) (lf 14161584277) (lf 14161584277)) (node (lf 16577650871) (lf 127550328799268) (lf 16577650871) (lf 16577650871)) (lf 927848736091652124))) (node (node (node (lf 92368171745412) (lf 1117012567442522202) (lf 92368171745412) (lf 92368171745412)) (node (lf 12617924756) (lf 882810539452432392) (lf 12617924756) (lf 12617924756)) (node (lf 1827035) (lf 6936642381429482881036) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 115454224498744) (lf 3326211) (lf 3326211))) (node (node (lf 31337759301653) (lf 981890277923356688) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564855) (lf 122607492284452) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 7969939272735994298380) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 1098989367538090058) (lf 3293515) (lf 3293515))) (node (node (lf 2214797329) (lf 1008926169741606936) (lf 2214797329) (lf 2214797329)) (node (lf 14832672909) (lf 122609103093816) (lf 14832672909) (lf 14832672909)) (node (lf 7986913395) (lf 891806189405683748) (lf 7986913395) (lf 7986913395)) (lf 107212852920336)) (node (node (lf 1053937981793255562) (lf 9298086850338686091310) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269451923604) (lf 1062972122370768988) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905708437736) (lf 972868784883171366) (lf 136905708437736) (lf 136905708437736)) (lf 963877533915988008)))) (node (node (node (node (lf 1138823) (lf 1135002774548742190) (lf 1138823) (lf 1138823)) (node (lf 7315365925) (lf 8855446063959214129210) (lf 7315365925) (lf 7315365925)) (node (lf 5973401625) (lf 882780298319003656) (lf 5973401625) (lf 5973401625)) (node (lf 70926889558109) (lf 8560136020396645777450) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9887580933094851559428) (lf 138546786795536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953443865) (lf 860278797688422412) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 6936741460621285212172) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 8707755018878469062716) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 1135043453861691408) (lf 12550627475) (lf 12550627475)) (node (lf 1613957) (lf 129757338239012) (lf 1613957) (lf 1613957)) (node (lf 7181262891) (lf 765693304271880212) (lf 7181262891) (lf 7181262891)) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 8265069172313467502620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 107764957970500) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681444) (lf 882808885621522468) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 136352529055760))) (node (node (node (lf 4630683653) (lf 1116999922454822970) (lf 4630683653) (lf 4630683653)) (node (lf 925743) (lf 8855446074954330406990) (lf 925743) (lf 925743)) (node (lf 9224371956933029675210) (lf 891787497708126216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139544861982818492) (lf 8707908131370195288106) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1812111379) (lf 1080956277062172688) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1062972117002059788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 990868890009927692) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 8707755023276515573828) (lf 3424567) (lf 3424567))) (node (node (lf 103914654638221) (lf 927837185984806936) (lf 103914654638221) (lf 103914654638221)) (node (lf 5436399625) (lf 882810541734133802) (lf 5436399625) (lf 5436399625)) (node (lf 1135039063399416036) (lf 7305757411287486660628) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277173)) (node (node (lf 22542605918217) (lf 7600923341861002149928) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309215443) (lf 1004423676470984774) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 945864778902454308) (lf 16980549861) (lf 16980549861)) (lf 123158389325848))) (node (node (node (lf 13355786375) (lf 1080977171206242382) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357025861650) (lf 9298240000213807661152) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980386013) (lf 8560181037701221892104) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 909835981346619448) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312403) (lf 1008906378532012048) (lf 10537312403) (lf 10537312403)) (node (lf 12685107357) (lf 1004418175557320724) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 7969885229540465754124) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 1044943972181082182) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1116998268757737496) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 1004411580500721714) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1098959680724140052) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 11342758024) (lf 8264979110216524578862) (lf 11342758024) (lf 11342758024)) (node (lf 14832836757) (lf 134155384815696) (lf 14832836757) (lf 14832836757)) (node (lf 66528306077785) (lf 1062964968028782628) (lf 66528306077785) (lf 66528306077785)) (lf 1008913529384468508))) (node (node (node (lf 11275411590) (lf 1117015865977405536) (lf 11275411590) (lf 11275411590)) (node (lf 134153036513428) (lf 1004413776705437704) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555800657) (lf 8707529812508821061644) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440913) (lf 129749620490296) (lf 3440913) (lf 3440913))) (node (node (lf 48932092846101) (lf 1135012667535654928) (lf 48932092846101) (lf 48932092846101)) (node (lf 96718788228421268288241696) (lf 107764957872164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 8707908114877520871436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 1062964968028782672) (lf 3457359) (lf 3457359))) (node (node (lf 6510092321) (lf 1117015860944044056) (lf 6510092321) (lf 6510092321)) (node (lf 120959836651660) (lf 118760074313784) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986896979) (lf 1044928579017981988) (lf 7986896979) (lf 7986896979)) (lf 107214061027344)) (node (node (lf 499755) (lf 8855446057362144362542) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 630578717038575624) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 7969840207837843128358) (lf 2056315) (lf 2056315)) (lf 1080971124227833896))))) (node (node (node (node (node (lf 155653) (lf 878301994572759086) (lf 155653) (lf 155653)) (node (lf 7315218469) (lf 9298276001523035996206) (lf 7315218469) (lf 7315218469)) (node (lf 119311441649815) (lf 7305541231908302716936) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 9002983976757023670310) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033517067) (lf 1135043458626453624) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 972882532000006152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890961569) (lf 891789696731217932) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326229) (lf 1044953867785797688) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 1135020364117164048) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 122609103093796) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 891794094777729044) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293523) (lf 8560262143176444936274) (lf 3293523) (lf 3293523))) (node (node (lf 303139) (lf 6420223628153316507676) (lf 303139) (lf 303139)) (node (lf 61028331806791) (lf 134155384815672) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662547) (lf 97861903990820) (lf 16443662547) (lf 16443662547)) (lf 107214866432016))) (node (node (node (lf 1335435) (lf 1008913531129298998) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 8855401031261475225664) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901657) (lf 1062924286098178056) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 8560172049193664806954) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301739535) (lf 927827290380009488) (lf 5301739535) (lf 5301739535)) (node (lf 11511308769138242404392) (lf 122604942196748) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990887) (lf 8560054939110678544396) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7969939299124273365052) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 1008892084880637976) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 122606687027238) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 8707628896098669903892) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 127005875314855) (lf 8855446047466539712540) (lf 127005875314855) (lf 127005875314855)) (node (lf 7584096337) (lf 1044957722250641476) (lf 7584096337) (lf 7584096337)) (node (lf 16712114419) (lf 990895278289027108) (lf 16712114419) (lf 16712114419)) (lf 95668450738200))) (node (node (node (lf 10000375941) (lf 1008911880586788928) (lf 10000375941) (lf 10000375941)) (node (lf 532521) (lf 8855419057754612645974) (lf 532521) (lf 532521)) (node (lf 1810525) (lf 846751502105542664) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 7969876243231931924530) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 864786790262095888) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 1004393986301149204) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 7453331359479384997900) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 7969939303522319876164) (lf 3277113) (lf 3277113))) (node (node (lf 8117414157133615939732) (lf 1135002771930857496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094341) (lf 1004418177033715754) (lf 7047094341) (lf 7047094341)) (node (lf 7449731119) (lf 8707709960891962720276) (lf 7449731119) (lf 7449731119)) (lf 3424633)) (node (node (lf 57727112241161) (lf 8855419032465845207080) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564352197) (lf 1004418179181199434) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 1098987168514752548) (lf 7986667575) (lf 7986667575)) (lf 756694358065217564))) (node (node (node (lf 13356032135) (lf 1080981569252753494) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 105012487553032) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353181) (lf 1044909887320621064) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 1044943972181000248) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 927843783054671888) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898730652) (lf 1098983322371915796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 7969903243938975268876) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 8707809067571555745862) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 1080977167783411736) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 1044957721042681906) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 846767993437601828) (lf 132507192107241) (lf 132507192107241)) (lf 3506559)) (node (node (lf 1400875) (lf 8043645202929371578414) (lf 1400875) (lf 1400875)) (node (lf 14832672917) (lf 1099000918718709842) (lf 14832672917) (lf 14832672917)) (node (lf 113643749955258445950812216) (lf 1062970465587003428) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 783718705078321192)))) (node (node (node (node (lf 286739) (lf 878307492130979886) (lf 286739) (lf 286739)) (node (lf 499749) (lf 8855301946572114755638) (lf 499749) (lf 499749)) (node (lf 9076798002144061472918) (lf 8707493781512778776584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 972870983906426922) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624254603) (lf 100059182202896) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161174) (lf 1044957718224109576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 1044912086343516172) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 1099008059235991608) (lf 3490073) (lf 3490073))) (node (node (lf 3959644171) (lf 1008926169741606928) (lf 3959644171) (lf 3959644171)) (node (lf 1614019) (lf 122609640030244) (lf 1614019) (lf 1614019)) (node (lf 9150666052579048063144) (lf 972858889278357524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490135)) (node (node (lf 1400995) (lf 7600842270470639566876) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 1004413780195098684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 111055640920100) (lf 16846315731) (lf 16846315731)) (lf 113262784528400))) (node (node (node (lf 1409359877) (lf 1135014320695902262) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 9150666030031676768320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950553) (lf 7231889363602151653384) (lf 16711950553) (lf 16711950553)) (node (lf 139105067180221) (lf 8560181056392919564330) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 13892968591) (lf 783718697226534928) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 1004413776973873164) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 8707664920497642422284) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8707836083671761879100) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280084) (lf 783718697226534936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 1004418176765280294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 909808493555810324) (lf 8389533805) (lf 8389533805)) (lf 3178857)) (node (node (lf 8486322024707362447522) (lf 7600842277067709333544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 891820483057057828) (lf 2007283) (lf 2007283)) (lf 107215269134360))) (node (node (node (lf 1006706695) (lf 1080969471201927232) (lf 1006706695) (lf 1006706695)) (node (lf 925761) (lf 9150593984532266614870) (lf 925761) (lf 925761)) (node (lf 68725987057693) (lf 7305793433487435923464) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 945859281344233528) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 1008901980485435408) (lf 14161436819) (lf 14161436819)) (node (lf 4362575901) (lf 846758098034458644) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 8707709956493916209164) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 8707854102468317904964) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 1135007169977434136) (lf 1319067) (lf 1319067)) (node (lf 7046995977) (lf 1044940128319766570) (lf 7046995977) (lf 7046995977)) (node (lf 16175194287) (lf 7969885233938512265236) (lf 16175194287) (lf 16175194287)) (lf 3187075)) (node (node (lf 31338833158153) (lf 6863008546213539004462) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443482323) (lf 1099000918181838922) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 115454224498724) (lf 16712130743) (lf 16712130743)) (lf 837759151358033948))) (node (node (node (lf 1677860873) (lf 1008926176385433690) (lf 1677860873) (lf 1677860873)) (node (lf 16443220147) (lf 1004400582565707784) (lf 16443220147) (lf 16443220147)) (node (lf 778327) (lf 666609713080860684) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 972888576092618808) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 1135009369000722448) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 105014769303588) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1044912086343876620) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 9003074066341757288518) (lf 3162443) (lf 3162443))) (node (node (lf 2214830097) (lf 1080981565829988376) (lf 2214830097) (lf 2214830097)) (node (lf 14832722061) (lf 122608700391480) (lf 14832722061) (lf 14832722061)) (node (lf 16175186152) (lf 93462246801444) (lf 16175186152) (lf 16175186152)) (lf 10938941456)) (node (node (lf 129205167022219) (lf 9298023799943902789678) (lf 129205167022219) (lf 129205167022219)) (node (lf 990910679371776148) (lf 1062972122102333528) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 136905775456473) (lf 7969759143044550311974) (lf 136905775456473) (lf 136905775456473)) (lf 864783498371137576)))) (node (node (node (node (lf 1204357) (lf 1080959579020197934) (lf 1204357) (lf 1204357)) (node (lf 892989) (lf 9150593966940080570422) (lf 892989) (lf 892989)) (node (lf 66526963769431) (lf 765686706262540296) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 7305757423382114566186) (lf 16846119099) (lf 16846119099))) (node (node (lf 1155085) (lf 123151744958480) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 1004384090159480844) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 7969741114352389636108) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 8707746011679214305340) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 1135030259721961488) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 122610311200804) (lf 1613893) (lf 1613893)) (node (lf 1117024664621449384) (lf 747678905762365460) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375457)) (node (node (lf 56628540203047) (lf 7084369465202851627036) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 891820491177246788) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 120952453529636) (lf 2007157) (lf 2007157)) (lf 123158389325840))) (node (node (node (lf 2483134469) (lf 1008908582051905594) (lf 2483134469) (lf 2483134469)) (node (lf 385065) (lf 8265123242996786741326) (lf 385065) (lf 385065)) (node (lf 67626206978123) (lf 8707628889501600137224) (lf 67626206978123) (lf 67626206978123)) (node (lf 1139548161054703804) (lf 8560262121186212380714) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5435957257) (lf 927833887449874448) (lf 5435957257) (lf 5435957257)) (node (lf 7010609527555859234970) (lf 1004421473555382284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 76971183112204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 7748524331441874059332) (lf 3309875) (lf 3309875))) (node (node (lf 103914386186381) (lf 1080956277062172696) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294601) (lf 1062954526560845862) (lf 4765294601) (lf 4765294601)) (node (lf 16175177957) (lf 990873288056438804) (lf 16175177957) (lf 16175177957)) (lf 3457393)) (node (node (lf 1384489) (lf 9297942731852075089960) (lf 1384489) (lf 1384489)) (node (lf 12470404365078690807826) (lf 1004418178912763974) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114405) (lf 1062957271447273508) (lf 16712114405) (lf 16712114405)) (lf 119857706909720))) (node (node (node (lf 9597689991) (lf 981897981551394894) (lf 9597689991) (lf 9597689991)) (node (lf 7583834129) (lf 9298167939321234718810) (lf 7583834129) (lf 7583834129)) (node (lf 1843421) (lf 8707745983091911983112) (lf 1843421) (lf 1843421)) (node (lf 8658067569) (lf 107757508788280) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243006692703223812) (lf 837769590141796368) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953559227) (lf 1004411578487455764) (lf 12953559227) (lf 12953559227)) (node (lf 1099008067021611204) (lf 7453376395475658784780) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440961) (lf 8707773038774536716358) (lf 3440961) (lf 3440961))) (node (node (lf 1826977) (lf 981890277923356696) (lf 1826977) (lf 1826977)) (node (lf 7047159817) (lf 1004406082942500914) (lf 7047159817) (lf 7047159817)) (node (lf 16040911023) (lf 945837291111841812) (lf 16040911023) (lf 16040911023)) (lf 3416479)) (node (node (lf 7046897705) (lf 9297978763947629002798) (lf 7046897705) (lf 7046897705)) (node (lf 16443400341) (lf 122610311200848) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 129749620490276) (lf 2039929) (lf 2039929)) (lf 963877533110681628))) (node (node (node (lf 9195012228) (lf 1135026965952036954) (lf 9195012228) (lf 9195012228)) (node (lf 16376103090) (lf 1004410478170505224) (lf 16376103090) (lf 16376103090)) (node (lf 1827031) (lf 666609716033650700) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 118753162035256) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188949) (lf 1008911876090232848) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564847) (lf 12818251812) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 8117540246923703418892) (lf 8121032805) (lf 8121032805)) (node (lf 3342667) (lf 8707836091368343273546) (lf 3342667) (lf 3342667))) (node (node (lf 4362346521) (lf 1117012562409111576) (lf 4362346521) (lf 4362346521)) (node (lf 15906414733) (lf 12818448440) (lf 15906414733) (lf 15906414733)) (node (lf 8255348851) (lf 93463857414180) (lf 8255348851) (lf 8255348851)) (lf 92369915805712)) (node (node (lf 1053944578863022218) (lf 8265105211006091182126) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098999269854576788) (lf 1062977070374420584) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136905708437720) (lf 1062940778772758566) (lf 136905708437720) (lf 136905708437720)) (lf 1008898686447255592)))) (node (node (node (node (lf 1204359) (lf 1135014320159031342) (lf 1204359) (lf 1204359)) (node (lf 7315169293) (lf 8043708263219759530048) (lf 7315169293) (lf 7315169293)) (node (lf 66526426882073) (lf 891787497707962376) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 8707709972986590625834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246853) (lf 756690501989793808) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023593) (lf 1004393985764278284) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 7231889365801174908940) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7969903270327254335548) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 783712100156669976) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 134153237332004) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 6936741465019331723284) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 88859811120682653817520134) (lf 9298086840443081441308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 122608700489796) (lf 5436465169) (lf 5436465169)) (node (lf 1675405039932162148) (lf 891816085010481188) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 138549404860432))) (node (node (node (lf 4630814725) (lf 1135009371618508858) (lf 4630814725) (lf 4630814725)) (node (lf 3154452497) (lf 9150593980134220103758) (lf 3154452497) (lf 3154452497)) (node (lf 8191345281055680184474) (lf 74772159856648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 9003056036550084984874) (lf 1007735) (lf 1007735))) (node (node (lf 3422724115) (lf 1116985074618007568) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 1098983321835044876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1062926485121597452) (lf 7047258149) (lf 7047258149)) (node (lf 3506487) (lf 7969903274725300846660) (lf 3506487) (lf 3506487))) (node (node (lf 121508719763613) (lf 963865983540641816) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047159879) (lf 1004410480452206634) (lf 7047159879) (lf 7047159879)) (node (lf 1957999) (lf 7453331363877431509012) (lf 1957999) (lf 1957999)) (lf 3309941)) (node (node (lf 57727112241189) (lf 8265006128515753967656) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 1044957722384859206) (lf 16309248211) (lf 16309248211)) (node (lf 2072821) (lf 972886377069330468) (lf 2072821) (lf 2072821)) (lf 131952334995480))) (node (node (node (lf 11208351879) (lf 1080977173353726030) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 127558314950719) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 8707754990291166740488) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 108857020432440) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286293) (lf 1080963973643681808) (lf 1286293) (lf 1286293)) (node (lf 16980091067) (lf 1004421474092253204) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 8117459182130410602508) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 1062958370958999622) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 1135012667535654936) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 945860937054306354) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194665) (lf 8117513229723985657876) (lf 7584194665) (lf 7584194665)) (lf 3383707)) (node (node (lf 15570641062) (lf 8855274920576303972398) (lf 15570641062) (lf 15570641062)) (node (lf 16443449541) (lf 1004421478253002834) (lf 16443449541) (lf 16443449541)) (node (lf 66528306077753) (lf 990910671452045348) (lf 66528306077753) (lf 66528306077753)) (lf 1080971123422527516))) (node (node (node (lf 11275411588) (lf 1135030262339436640) (lf 11275411588) (lf 11275411588)) (node (lf 16376103060) (lf 105012487913480) (lf 16376103060) (lf 16376103060)) (node (lf 106389051217826615441096736) (lf 765688905285795852) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3457297) (lf 134148203872312) (lf 3457297) (lf 3457297))) (node (node (lf 48932092846089) (lf 981897974504865808) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953567420) (lf 122608700391460) (lf 12953567420) (lf 12953567420)) (node (lf 136905372803303) (lf 9003074034455920082956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490127) (lf 990910671452045392) (lf 3490127) (lf 3490127))) (node (node (lf 12953329821) (lf 1135030259721961496) (lf 12953329821) (lf 12953329821)) (node (lf 129755929673868) (lf 122610042732600) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255332403) (lf 1062942977795899428) (lf 8255332403) (lf 8255332403)) (lf 107214597963792)) (node (node (lf 352269) (lf 9150593962542034059310) (lf 352269) (lf 352269)) (node (lf 47834326425623) (lf 6272523563778688778248) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 8707709970787567370278) (lf 8389615731) (lf 8389615731)) (lf 1116999921246863400))))) (node (node (node (node (node (lf 286725) (lf 837765199141748782) (lf 286725) (lf 286725)) (node (lf 4093992973) (lf 7084387493895012302902) (lf 4093992973) (lf 4093992973)) (node (lf 9076798002144061571270) (lf 630578719991365640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 846770192461004842) (lf 16980599027) (lf 16980599027))) (node (node (lf 9597722763) (lf 85763786211344) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 1004421473286946824) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709958095064) (lf 909804095509135372) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375385) (lf 1062968266563715128) (lf 3375385) (lf 3375385))) (node (node (lf 1946378259) (lf 1008923970718318608) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 12818448420) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 909808493555646484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342675) (lf 8707836095766389784658) (lf 3342675) (lf 3342675))) (node (node (lf 319523) (lf 8855193845887406506012) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 882810542942093372) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 972875381952888868) (lf 16443662515) (lf 16443662515)) (lf 105564055535632))) (node (node (node (lf 1597579) (lf 1080963977066709046) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 9150548936441364922432) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101272279) (lf 6936723444023752441864) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658288700) (lf 8707746001783609655338) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301985295) (lf 1008892084880637968) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 882810539720867852) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8117513251714218213436) (lf 3326245) (lf 3326245))) (node (node (lf 51129237069845) (lf 1080949679992307736) (lf 51129237069845) (lf 51129237069845)) (node (lf 963883583311200390) (lf 1004410480183771174) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 7969795161945964691476) (lf 16846250155) (lf 16846250155)) (lf 3260771)) (node (node (lf 100617059360903) (lf 6715398561528040243240) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223377) (lf 1062957277017636932) (lf 6510223377) (lf 6510223377)) (node (lf 16712114419) (lf 1044938474622779428) (lf 16712114419) (lf 16712114419)) (lf 107214061027352))) (node (node (node (lf 13221601413) (lf 1008913531800387648) (lf 13221601413) (lf 13221601413)) (node (lf 335889) (lf 9150566962934502342742) (lf 335889) (lf 335889)) (node (lf 68725987057755) (lf 8117414143935113560072) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 8117540267814424346674) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 927837185984806928) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 1004396185324437524) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 846753701128798220) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 8117540277710028996676) (lf 3359035) (lf 3359035))) (node (node (lf 221207) (lf 981884780365135896) (lf 221207) (lf 221207)) (node (lf 5436383241) (lf 972882534281707562) (lf 5436383241) (lf 5436383241)) (node (lf 16175194347) (lf 7748515297854340235284) (lf 16175194347) (lf 16175194347)) (lf 3449251)) (node (node (lf 3825541157) (lf 8855446054063609479208) (lf 3825541157) (lf 3825541157)) (node (lf 16443449555) (lf 1004421477716131914) (lf 16443449555) (lf 16443449555)) (node (lf 16712130803) (lf 111056043720740) (lf 16712130803) (lf 16712130803)) (lf 783715955829489692))) (node (node (node (lf 1122313) (lf 1080981571400237142) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 122604673597448) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 1062924286098538504) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1062958370958917688) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 1008908577555300368) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1099000914557960212) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 945832893065330700) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 8707836089169320017990) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627507527822) (lf 1117005965339246616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 1062972119552196658) (lf 14832722117) (lf 14832722117)) (node (lf 132507124990184) (lf 91264834125860) (lf 132507124990184) (lf 132507124990184)) (lf 3539327)) (node (node (lf 3959808043) (lf 8265006131814288850990) (lf 3959808043) (lf 3959808043)) (node (lf 16443482261) (lf 1004423677678944344) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445145505848) (lf 1062977062656868388) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 878297596123529256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891932828155950) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303117) (lf 8265069186607118663734) (lf 303117) (lf 303117)) (node (lf 9076798001593970114710) (lf 666607514057605128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 990885382684344362) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476787339) (lf 102258473893904) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 1062972116733624328) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876645) (lf 1062926485121433612) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 882808886426894396) (lf 3522841) (lf 3522841))) (node (node (lf 6107127819) (lf 1135026961187029008) (lf 6107127819) (lf 6107127819)) (node (lf 1630403) (lf 118760074313764) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 990873288056274964) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539287)) (node (node (lf 1466531) (lf 8264925057125391384604) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 1004418178241675324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 5369167908) (lf 16846315699) (lf 16846315699)) (lf 117660831105040))) (node (node (node (lf 2483101701) (lf 878307492936286266) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 8043744299713359953998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354476007638) (lf 7305676339897124077576) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104664527069) (lf 8707755008982864412714) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140957193) (lf 819747494782369808) (lf 1140957193) (lf 1140957193)) (node (lf 103916399648939) (lf 122604942393356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 846753699786588172) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8707908141265799938108) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280076) (lf 864783491727163416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436399685) (lf 1004421475300212774) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314408036) (lf 81369229623316) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 8264925063722461151272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 1004413780866187334) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 107757508788260) (lf 139104933028069) (lf 139104933028069)) (lf 113262784528408))) (node (node (node (lf 2617319431) (lf 1080971125838446656) (lf 2617319431) (lf 2617319431)) (node (lf 925713) (lf 9298167937122211463254) (lf 925713) (lf 925713)) (node (lf 1810651) (lf 882780299124572168) (lf 1810651) (lf 1810651)) (node (lf 1958079) (lf 990895278289027128) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 1080959575597105168) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 882810540257738772) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 882782498147827724) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1080966172666970136) (lf 1319063) (lf 1319063)) (node (lf 7047159889) (lf 1044957720505810986) (lf 7047159889) (lf 7047159889)) (node (lf 16040943823) (lf 8707754996888236507156) (lf 16040943823) (lf 16040943823)) (lf 3219847)) (node (node (lf 57728185999397) (lf 7084369475098456277038) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832787605) (lf 122609640030288) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 118753162035236) (lf 16577880279) (lf 16577880279)) (lf 878304192388087836))) (node (node (node (lf 2751602697) (lf 1080983768276009050) (lf 2751602697) (lf 2751602697)) (node (lf 16443138197) (lf 105012487716872) (lf 16443138197) (lf 16443138197)) (node (lf 778319) (lf 6272559594774731063308) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 990902974870536248) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 927847081589604368) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 122606955348004) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 1062926485121794060) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 972888576092667978) (lf 3244363) (lf 3244363))) (node (node (lf 4362346525) (lf 1117010363385823256) (lf 4362346525) (lf 4362346525)) (node (lf 15906463885) (lf 108864469516344) (lf 15906463885) (lf 15906463885)) (node (lf 16175169768) (lf 846770192460890148) (lf 16175169768) (lf 16175169768)) (lf 13086425104)) (node (node (lf 837765199679471754) (lf 8265069182209072152622) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098999269854691476) (lf 1099000919121363032) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905641238745) (lf 882796790993584166) (lf 136905641238745) (lf 136905641238745)) (lf 878307491728326696)))) (node (node (node (node (lf 1335429) (lf 1080971124630487086) (lf 1335429) (lf 1335429)) (node (lf 892941) (lf 9150666024534118629430) (lf 892941) (lf 892941)) (node (lf 53332287348761) (lf 74770549080072) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298289549712696230074) (lf 846770193803214890) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140957189) (lf 131948911722512) (lf 1140957189) (lf 1140957189)) (node (lf 31339772715033) (lf 105012755988492) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 891816085681651772) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 1117024657037197328) (lf 12550643867) (lf 12550643867)) (node (lf 1459221259480481796) (lf 127556167467044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 747678907372978196) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 8855256896282189807644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 1004411581708681284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 129749620293668) (lf 68727597867123) (lf 68727597867123)) (lf 131952334995472))) (node (node (node (lf 4630618117) (lf 1080966176089964602) (lf 4630618117) (lf 4630618117)) (node (lf 532527) (lf 9150566958536455831630) (lf 532527) (lf 532527)) (node (lf 51133398212635) (lf 846751500763332616) (lf 51133398212635) (lf 51133398212635)) (node (lf 1139548161054572732) (lf 8707836073776157229098) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 82209907356971112272592904) (lf 963862685005709328) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227824150620029098) (lf 1004423672578670604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945832893065134092) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 7969885260326791331908) (lf 3326259) (lf 3326259))) (node (node (lf 88521223348365) (lf 837765192095219736) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973352519) (lf 1099000915765919782) (lf 5973352519) (lf 5973352519)) (node (lf 16980517101) (lf 1062930883168108564) (lf 16980517101) (lf 16980517101)) (lf 3482023)) (node (node (lf 2751782949) (lf 8855256902879259574312) (lf 2751782949) (lf 2751782949)) (node (lf 12470512451469747699730) (lf 972886383981690950) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2040053) (lf 909835981346619428) (lf 2040053) (lf 2040053)) (lf 119859854393368))) (node (node (node (lf 10134560903) (lf 1008919577168183374) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9298239996915272777818) (lf 1466419) (lf 1466419)) (node (lf 16980386013) (lf 891787498379329544) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 972885277557686328) (lf 8658067553) (lf 8658067553))) (node (node (lf 1243008891726479364) (lf 864791188308672528) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115557187741) (lf 1004413777510744084) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 891789697402585100) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 9002920943954426413126) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 1008911876090232856) (lf 1269911) (lf 1269911)) (node (lf 12101532535097922191368) (lf 882810542271004722) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16040714415) (lf 990873288056635412) (lf 16040714415) (lf 16040714415)) (lf 3506557)) (node (node (lf 7046766601) (lf 7084387489496965791790) (lf 7046766601) (lf 7046766601)) (node (lf 14832836805) (lf 127558314950736) (lf 14832836805) (lf 14832836805)) (node (lf 66528440393785) (lf 134148203872292) (lf 66528440393785) (lf 66528440393785)) (lf 981891931620196380))) (node (node (node (lf 92368171745412) (lf 1080987066810892384) (lf 92368171745412) (lf 92368171745412)) (node (lf 134153036513428) (lf 891817738707189768) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827023) (lf 7748299120674179547148) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 120952453726264) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 1080969471201902608) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 14965735460) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 8707836057283482812428) (lf 8121098345) (lf 8121098345)) (node (lf 3359055) (lf 9002983996548232970314) (lf 3359055) (lf 3359055))) (node (node (lf 6509830169) (lf 1135026961187029016) (lf 6509830169) (lf 6509830169)) (node (lf 15906611341) (lf 14965932088) (lf 15906611341) (lf 15906611341)) (node (lf 7852679251) (lf 972870983906312228) (lf 7852679251) (lf 7852679251)) (lf 107213658325008)) (node (node (lf 8633913991695749628042) (lf 9150548926545760272430) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1099005867393450088) (lf 1761367) (lf 1761367)) (node (lf 136905708339416) (lf 7231970444888118886438) (lf 136905708339416) (lf 136905708339416)) (lf 1008913530189774888)))) (node (node (node (node (lf 1335431) (lf 878307492667850806) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 8265069192104676802624) (lf 1433647) (lf 1433647)) (node (lf 8120967257) (lf 74772159692808) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 7305793452179133595690) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771370446980) (lf 783712100156669968) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524816023577) (lf 860280996711710732) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 7305676342096147333132) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 8117477222917199183932) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 837755296490422296) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 134155384815652) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 7231889370199221420052) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 100617059377319) (lf 8043744272225569259548) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 1004418178778546244) (lf 62128917192783) (lf 62128917192783)) (node (lf 1675407238955417700) (lf 909830483788398628) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 138551552344080))) (node (node (node (lf 9463472261) (lf 1135014320964337722) (lf 9463472261) (lf 9463472261)) (node (lf 4362461201) (lf 9298167932724164952142) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956933029675162) (lf 1044909887320424456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 846774590507515954) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570207763) (lf 1134999473395925008) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1099000914021089292) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1098955282677432332) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 972885277557784644) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 1008901980485435416) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973270537) (lf 891817740988891178) (lf 5973270537) (lf 5973270537)) (node (lf 7584211023) (lf 7748479269057321205780) (lf 7584211023) (lf 7584211023)) (lf 3342709)) (node (node (lf 3825541159) (lf 8855301938875533361192) (lf 3825541159) (lf 3825541159)) (node (lf 14698569875) (lf 1062972120894373958) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 990900775847247908) (lf 2023543) (lf 2023543)) (lf 131954482479128))) (node (node (node (lf 13355835527) (lf 1135020368882270286) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1004379691844468744) (lf 16308953267) (lf 16308953267)) (node (lf 139103322218653) (lf 909801896888844296) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 945864778902454328) (lf 8658034753) (lf 8658034753))) (node (node (lf 1237015) (lf 1116992771199516688) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1044957719029415956) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 8707754992490189996044) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 1098987168514834502) (lf 3260741) (lf 3260741))) (node (node (lf 1237135) (lf 963883575726948376) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 1004418177570586674) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194641) (lf 8707809040083765051412) (lf 7584194641) (lf 7584194641)) (lf 3408255)) (node (node (lf 127554691580040) (lf 9150422825756193669166) (lf 127554691580040) (lf 127554691580040)) (node (lf 14564237461) (lf 1044957723190165586) (lf 14564237461) (lf 14564237461)) (node (lf 66528305946681) (lf 1044953867785797668) (lf 66528305946681) (lf 66528305946681)) (lf 1116999920441557020))) (node (node (node (lf 1138699) (lf 1135030264486920288) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 122604673957896) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537184) (lf 76969572335628) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178773) (lf 972892974139195448) (lf 3178773) (lf 3178773))) (node (node (lf 84628054144109948558278664) (lf 1008919572671741968) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115624304800) (lf 108864469516324) (lf 106115624304800) (lf 106115624304800)) (node (lf 132506789404841) (lf 747678904554389524) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162451) (lf 1044953867785797712) (lf 3162451) (lf 3162451))) (node (node (lf 15100813469) (lf 1117024657037197336) (lf 15100813469) (lf 15100813469)) (node (lf 129757137682572) (lf 127558314950712) (lf 129757137682572) (lf 129757137682572)) (node (lf 7718199347) (lf 97860293378084) (lf 7718199347) (lf 7718199347)) (lf 102258473984016)) (node (node (lf 892971) (lf 9298167915131978907694) (lf 892971) (lf 892971)) (node (lf 103367511432038939215052822) (lf 630578718380752904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615723) (lf 7969876236634862157862) (lf 8389615723) (lf 8389615723)) (lf 1134999476013858856))))))
set_option maxRecDepth 524288 in
private def p23751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ce639387149e5f05f47b14f2b80aa015c0b3466f8cde1a6a786c4cb0a191d9e0a5872a8ecb006c0394763889a11fa3b0c54d04591d7615686cd8d9a1c823aac73b0c551d4e0228f4c8e9f11a479c41ab831606aa0e1c06703851d3614c8f2a8e8f12fc7a84741848a3e6239bc18b1ee50c5e1738f6e860b0c1418b471f82a63cba389c1851ead1bf601f8f48890311a4240428585d60a120cec187033906660c381988337061c0cd4197830e065a1b0c30906c106460c2819084b7062412d46db85ce3c3217dc2e705f50ede18583b686470c1c19143b386160eca1dac30b07690e2e237838a8d331b6c34c46d98db61b62366c6db0d991afe36d86be8d1f1b6c347414b8e3e052a34ac71f0d291b3e38f86fc8d1b1c7c346400f8d9e003a353c6cf0d4d1ade36786b68cdf1c4c33746798e2619e2382c7130e091cd639b87348df71cdc37d470b8e8e1c2a39dc7550ea51b263aa86c88e4f1d7439346738eba19ca388c75d0e211c263ae87088def1d7437b46c78eba1b1a35cc75d0d711cce399873a8d8b1ccc36246ef8e821bba361c74f0d851c8e3a687228ccb1d3433246ff8e9a1bfa31fc7630c7d1d7e3b3863e8eb71d7c31f472b8eca18fa394c7610c7d1c9e3ad863e892f1c9c24b47258e4a125a391c723092d1a7639584968d371ca424b414b8d36052a34cc69d029519ce34c814a801f19cc007466f8cde003a334c669001d1996332800e85570ba415542ad85d20ab221cc46b08710ffe23683fe871b11bc1c6435f86120d7a1b1c30906c50ee618583b888ff11a423f447d88d211f27c4c17b1f350c060c083009f07062c7c14f87831a3e22305c2f10c153db62678f6c9ecb16447b24f3d860a3cf27b0c4731ec13cb617a8f2c845b0bd4116423385ea08ca1cbc477072d07be0c681ee83e706340f941f1831a07c221dc47308750d961888364872311dc1c8438f88ee0e3a1cac47707290a2e179828a851f0bcc147429185e60a4215ec2f105790ade17882b6856b0bc415a41b1831606c20d9c18b036507d60c681f487830c4c1e0432b861e0caa207c475081d103623a840c881711d4205428985e60a22146c2f305193c6e1788f1a84d3063c13441f7831a07da194c30f06510c961878324864f0c3c193440788ea101a204c47508110bf617782fc888711cc221443f88e610fa21ec473087911062398440891311c4244448788e2121a245c47109150cb6187832c9ef306347bc44b389663e1a7a0c2f31e813eae2a6856c9f5309647b580d69f4f1ce42ce46898e3208be3a38688835706ac0d884eb045d1c3638f870c8d771d1c35d4fa39f4616727d2c54d0ad13e8e370873c9f431a0c39e44ef89de139c2f9432d80ca13c41964f9f815602a40154f9d894e00840d74f9b88d2198c23f4f99848e092447b416f82de0b0c7cbc10902593e5626585108d2f1b6c34b4f938496093445d448388d2120a7c8c4e70a213e3e2a4854709693e3638c87458e8e1d127c5c313061a0fc27c4c3110a5212d27c3c4a7004206c215cc2f105713e1600c802100e53e0e02c81b09f0313bc275865084b3062412c460b8c160ae27bfc7f10f5e0a6c4204f7d808201e27bdc30f09ca0ca20d6c18b09ce06b215dc2f105753de6294809303e908c617a82309e330bbc78c4f778aaa154425a4d1b9252026444c4c299852346c07c8e0c9eeb19042fb431789820c5a370c7130dc11a0e38986828e07131c0c287030dfe1ccc3a686a30e720644150859c8d0b1b3c3424f1d89e23c727b9c4cb09ce181a7b8c18105fd3dbe32c82fa9edb132c6da4f6b8d6219fa7b4c6070ca13d9e187847708ea0cb2358c74d0d613d9606683c085070bac14141c3838607340dd8df08d271c5c304c7550d25070e60f8d670386363a303c6090c0e12d20d7c18b035d3c760c58f1c9ec70bbc180439388ee02b41c94f618c1a0ef421f4f5f8dae1c7638f871c9ebb0bc430985470ca13d6e23982f10c2a19427acc5b10c6d3d5e25e81909eab15342b54f538e121d743434f518c3a167a7a7c305062d3d3604f8133026e059a7a5c3331cad3d2609d809e9e8f07e47064f458c3e167a7a1c2111d0d3d062e980ef05193cfe00d801300e93cf6262803b062d3cee05f80d69e7305c40a5847f0d321d7438a4f3781ae1a0635187330d013cd62f486509e671a3438f87489e63152c2b54f2f82a2053c1188647051d3cb62a682309e570bac07085c3050a179c35c875d0e853c967928211041e3032792cbfb042e309203ec08b013d01ee03e801100f5031e2f68650800f001c0028f24818b031c06281668727155c1c94f2985ea08ba793c4770aae0e5a6bcc2091af13c962bc82588d5f11dc1c946758cea1aba376c7390dcb1d3437646678cce1b92397c3751ba919b633687028cd719ac3974f238dde1d0438046ab8d561d3c35946f38e9e1aaa115c2f5045519c633886f29e43320c2678c8c8d531d34354467d8e3603ae39b867c81d303a4076802a81cf03ac073802a85ff0bbc17f4f1f8ad6132c2b64f1d80ca06c278dc2d71e3305f417f47518d8e1d743a84ca78422083c0fc8ca69bd3378410b8c8a992337a410b8c909e2f062c01084a703653c560c584a504ce06ca121cf11109e1e24121880c9e233c44789c817047e1e62788c24104aa1dea787c05d00c2059a786c17b05f5) (q (ReplayFast.packedGroup 6 0x2d42530c2f315360bd40d681d914fa29840da8a730321298601c908114c129ce53b8a7d15360bcc17a81ad03b21a9434186e11512298401c8a9114c229bc7a78a7307ba0f445428a81157b03ec55e4a89953641d484d8a9b14fa29dc3528a89210241d45ca868317620f741e28ae517c603dc55ec0bf01a92a2683a8b6f1706422c5b5833f07ba2dea53bca7d05e62a6c17a81ad036a29dc840819114fa29dc35286e115122a6c83a8f3d066a2b4a544c6a30e662a245cd8a769513165454d84e70c9e192c2678a8907ae0dc42fa856b0a152a262ca8a7d151209e483283ee95130bcc54d82f502c2139c0d9801d20ea0bc43258411078a103c54485d50b3a15c41348b5c9513054c245842e94ef29f454d82f305ea06b40da81d914c200e40c8869f0d4a1a8c37f86830dc21ccc79e8a7314ee0f141eb8a81151215dc05f8f3b0b3e112c1dc4a7d85e62a6c17a81ad03b241d453e8abd212e29ca55ecabd1726131c1798a9b05ea06b40da802f03222e4c0178a7d157a131c35286e11e9e2e6e54d9075172b2e6c5ca4a7d953641d41ef8bb114ef0bcc54d82f5035a076483a8a77150a0cdc53e4bb197a22edc1a88bb097a30cec19f8bd097272a6c17982f5035a076483a8aff14ca424457d83df067e2c3a55ed099157a0fa458e4abd85e62a6c17a84e70366004484c801b17260fa41078abc97270dd404f813f041a08445c95099a1322a6c84a8afaa133427484c8a9aa13b2a6c83a909b866a0d1c5d8509985e60bd40d681d920ea425e53b832f14f942560fc906f16752e6e19d8b9aa12717bc2855091866a2992847c0bd017e2bc48328b0aa11b10bc2bb85d50b39422e17982f5035a07645379075066a2dba837c2f105e60bd40f8906f03dd2e1e59d8201170d422617882f3019209a2843c0e3205e3cce7998100a10b1ccc2ce508387c217da5b0c08b03ed1c4e017871296bb15e42bb8b61078a2d72840c02f005a2b027eccfd90d7941fe2118a42964312e4590507d882e294a83dc4c70321241e20e8423120d41e64858899082e244a83bc46f014e052a446c88d052a2242340c0bd0d012c862bc8b20a0eb0bcc17a907389e201940d95071807203dc340506f8946006c0d9506d80b60caa835c0850a360d8a0a0c14105c941a63708f4e9643176c2ce4ae985e60bd417789cf053224e254dcae916422ba4830905f1535419e1ba8142a0cb0bc417980cd819a16441344b2183f22c82831ca2d05322832830c2f105ea416a82fc2f105ea3f4282ed0530321416e04581ee8d0303543408712a0b300e406a86810321415e272832aa0ab15fc06183b6a0a7167459ac7330d452a6e59a821d1535414617486030e4d1b4635c86d09a3f00f401c8d1ea09f06340c5822c8b1f14242b4458b8b1e162a826c6030c5116e62d485b91eed3fde0bc80a51fee120a30ac1230c2a10fa825c5b10be93fd632b8ff4a093042430182aaa08f060424550458cae111c2404f1b9e363f327e9c2d303ce3f4a821c44d025d41066d481c9189540fe364875a8c7f158c39a863e9f7f11341658fbe8d9b1b3423f46bf8d7e1c8281ec2d51f9940461d2901094af0e9452b4fb382e2042c2248fb308fd40b614c902c8ebb180c084875c850b0a6407085c3050940ee10b8211191940e610b821118fd40de65e820f1b2d40c66f3820f19f53d2e526897b083225aa526c41b084a29326f4c421206133de6f48211041e33da742ce851e96398281ac0ef081d1a260bb86889257111c495503382ee040a818c41f12df104c4b7502f8b821792816c0e1204540ae4dc89cb1fa6261a814c04300f1409e10b8de4a04b004c3b250238cba05dc2118688a0430b8417e501f85e2045c0b3501da03a0e741d48a40a03b245c1cd8902a037183c3098f1f09693f860368fe0a033260c2238974a02f19842968601088e18a27f1c1f30a9e3f8a80ac39b1479404e52c901187322902807c557015a0e52806c08b2017148c0f9500992260e7451e4515874e0e6448145138a26126428a41a78156069c1185007807e027a7f7c5571fdd4016115815f0521400e0368102a003149c0fa4fff8c0218a27fec1030d1a1af27fdc04100e93fe679580749fef0e2c37dc6fb0e353fd623f8f4d0c4d3d4632b8f509fe73e7c1184ff186260c4421e4fef815a08c27e7c3931ef23dca37ccfcf0df13ef67de812e9f7f04243018fbf025d3fb6022809e9fd705642204fe989e201941954f73815a3dca7f3c067032613cc0f0417f82fe122a7eec2f11fb93f967a6847e9fc714a435742ad82120ab208ac113022a00aa156c2cb05593f8607081029fbf173c3284fdd8c1e0ae42c5c58b0ca13f6e36b8fd98e3a120a7ebc05b00e93f56226865709013f4e08482ad8c060ab27e8c52303e132861078ca09f9f1c2c1ff468989061a240814fcd845608c42a881f49f4f0bec7d381029f97029c1c64fc98c2a110a7e3c4131f8b0c7c2e28fc381ca0ffa7e0c12308813efe3148fbd8d2e1d627ddc1f305793d467a884809f73116c2454f4982fe3d227dbc1230c2a11027dac5390b7218ca7d9c693025d3ec67af84809f5f13342884fad821204ba7d3c68d0dad0d6618f83589f373cac03b4f998a9a3ca27b9c5571e513dbe33686de9eaf1bfc7d344398c0210e27a8c6291e9b1cec38b430185de0c027a4c45d0915) (ReplayFast.packedGroup 6 0xec600d809e8097104414e895f08ea11dc1e6830d07ca0f8c1e5837306e20d9c56f8bf70c0a2f7c55c8bf5179224cc18583b107f200cc0408519097e2ef41968325064e2ccc26b804b030e19ba1e6c95f08260f32499c47508e60ebc2bc8bdf1eca2d921e6c3cd0c9210442f8895f08e210644bd43cd974a0a744af83cd17be0fe45de892188ea11dc1a5832700b62a3248fc47108ee258c20a89668c0b11c4239897312be19245f485f10c091ed623a847315d118fe23a847308ee0c9419384a300360d92302c41512e90b8e7d0859e853b2fc4322864908e62dfc4a685f312ba18cc31b82e305c224cc14e8975089224a214ecbf116fe19244a685f312ba1914319863705c60b8449982dd17ee29740b184730cba175c30287b70f6a255414a829d128e2c0c49846058a56119c23b84491242247c30285370c7e249a499c64502c611c432487bb0f7225ec4ab8295053a25244998b039f6a14cc146828f04be06960d284b48c7f14fc1cf863e92bb2fc42388649129a17cc5fb8b7f08ea2c1c4ae8b0312f525762388473124a05540ae844701ba051416f889b04962572583c47108e619244a685f317ee2dfc23a89751607177c581494d97e211c4239894d0b7a24964928b0712e611344bb4b078892112c4be494d96fe2fc40aa815d129a03740a2494d82c6192423982e304da0b7c146894d128e255414a85b712e925362388473129a255c4a482950b6e25ea4a6c44712ba253414a85b720312c0e2178be895ff17cc2174a45942a1b8a517cae907e525ae238847508e611dc5218a45073e28ba4afc64d0ada11dc23a895f08e225ac4b6839f17ad2be6238847515f2106420f842512d52be65f48a8706a62f4a57ac5d508e211d42118a4c95e3032c1e04ae986263d92555c29901a92a76555832d15392b9602d83268c57195c3154ad38afa180c12d492b83160772305c2dd0c152496491892b12492b3e05e857901aa3dac12d4907920e41e2560c2a703e92a6e029819a8d6b192c38286b4952f0abc0fa436181020d82548c43107650d8628c83608cd31bcc3344a7da10a125a50ac68501a916ee2dd86349417174c81a4a079ede3d3a4cac6f30d411cc635286e1007a13247a7414182820004355c4c916991a461e785e4828300040a081ad16ae2a9c5679061007202f459d8691167e08840cc469d898e15e40c882590c3f1ac434f41998c3e1a7c0c88491091a096435581988c3f1aa4358861e8d2305045ab81ad05022daa325c0c30afe0ee2318d0770e55124e8308b3a879f1b643a542a38e661cc2003c25b0d6e1a72000c14115f62bd457881ad05022a5c00084910982131458c8b1d14fa2bb400382a305522b041ea8b0b01862a6a155c43307710aa605e803b01aa3dac12c42a394fa2bb40d6828105e20bcc177829f15d2079c503400794fa2bb417882ef000e0aa457c863105ca09c40928ac1017a00ec7d4400785e20bcc2db8a0a80032bc42498ac1000206b414082a3163a0aac5858007160d0aae2bc81ad05020bcc17780c304b21ad435887050e720ee42cf859d0bbe0a7c58780dd07b626542258b12854706b414083d507c22c2c587857f0186096435a870508360eda000cac1035a0a0400080c316162c1c1ea8007963a054c179864b079e0f24589848b161e17d42ef847b142900065608b070002001c3488b1c800f06b41408579055500060d6828100021a4458e80070d661bcc36181bf032e08dc151469187c20d0c5874493952e2bc401d80bd035a0a040df8493024a035c830867f15da1aa435882210c3f066424a82588927033c17882ef04e609e42de82e48557096483486b482831a4454b8141163a09b457c906103f62bb20a0c691152e05048308aec82831a4457d8493152e05048448ac100760bc4179826901724194585857715a6167454d8f3d16321b8c572868501ae03540b582ab15e905068328b0b0aee12ac5488aed02822c6430f8a9b86ee0dbc5898b03010a146c21983b91e460d8a30fc4ab15222bb48328b0b0aee00148478ac104d62bd457c8f4f0dbe1ccc54d859c828312ac5488aed02822b04135820915f105068328b0b0aee2d0c39e859f0c320bc4177861f0c3a2be40a08b1295a72d0c39e44938d22124c2628afa89271a4483282f105e62bec58e858704d209bc05c8b0b158200ec25d84c10922124c0d6818705e20bcc2c38269003a09b457c8b17152e2c6457a8a7d15da2b4c33f86ff076e0fdc1b78b03010a1994029905715fd2b4e06a80d701f604ac58783d916251a4656984c9098e130c5538bab174e09b453e8b8685571654832825705e20bcc1778299053e281c08483f3088a04bc34886c7055641242ba859e95a72b4c5a6cb3f15012d0e3708f3c950300f45404b3f836e06b2569cad3154d2b962bb8f4495a741840fc8b3a953706b417c822115d12a4617882f516c12a065408190951317742ce4a858ae21672540d0690d4929f617882f50a462d82530c08108660d8a0d6ca9b20de06b483a8a8114fa07e45304a81953641bc53081f9168529f619c8b3e94ef0f1c2fb41ad835a2a6c53081f920de2d32539c239049627a2532c8f7046e233a530c1ad162e2a6c83a8aff06722c1a0d6ca9b20ea0bcc17a81ad03b2298457f8a6506762c1a530ca610992130c54d906f041e07e484a8a9f06ea))) (q (ReplayFast.packedGroup 6 0x2a2c2ee81cf20b9181639c84b915122a2a2c3c605160225bc34d860509e61b845a0891f172e083c53e836b175e161c23d826b04022e2a370c96f0d3618145948059031613cc370803708f629f402080c9011600ac186891f172d1b8630283cd175e2a2c0e784bd0072064435286e10b0e3d3c5cb458792de1a6c3da8ab9151600e40e784bd03221a943418abd12d618142c383dd0aee257a2c3c30d039e12f401c81910d461ccc34f81850f6a2ae41858b2903160d7439185170a322efc26984b50b0e2a244af496f8c0a2ca402c835d0c9a05940b1864904ae2a2c14681b1036606d45808f29097a25bc4af8a8d017a00e40c8869f0d4a1a0c5608ab90afe2b7c1078a7c95bf0f345d7830901162a82560c3c701aa03ec4b54aa18d620624391825b0a2e2b02546cb0109e611ec138820d171525be545864d08e2192423b84f30b2a17742f98bb30ada1584809495d9e5206ca34dc47508ee2b7a246cb35032110de01c80d486bb137426d8aeb15722a2c279896f0d36073c23d803714fa2a844b5848d092a0d241ae836b086e0fa44af8a8d0e721cfc37f86a7032200141dc843306e62572575c4f312de11ec26e84db154225ac1e9834906b92b7e5ad832d164525be55084db09ba25ac54580fb0c9213cc2fb85e108e225ec23a896e957311d423b8b2d065a2ed2550c47108ea192427985e315fd2a760e78190951b123424a8a8894d311d423b8a79065a29a2545c47508ee2dc41968b24950b07443894a7d88ea11dc54e469b88ea11dc34d4a5d811607ca52bc059205129562398477011a0d92529caa1079a2ab2521cbcb08662f8201bc037041e290c1b4804b123e2bf2521ca43041e00dc1e6875f84162bba34bc6970ebd291e30e859a9487012c5218036948b15dc2ce4a4395c618fc5df833d06662fb41ef8ba8947b08741018b52806f083c01b4a3197420d3c5ce4037806e085c58d89a106e22bf24d0c91f0095267e29181f493330a04593491f869a0ccc1a2872997660ff453f469b89ba136c2edcaeb065a2c0201bc03708f7012c56c833915aa0ff41a98a62806f11ec39480370d36176c1ef83d3009619242f8899907a6247c2198355067a2a0c1fe8bb4933311c4239847717ba10cc5298a3712ab0e645e945db8e5211ec01b869b07a6012c1ef89550bb6012c57c83fd177225ce19c8bd292ab11c423a847317de2f94219841f0832290a378c97317de17845c2469b80961a6c1ef8bc68d370d5419e8a7b07fa2eba21bc47508ee137426d8b2b065a2eba01bc47b12aa00da006c4330612298437886710cda1a6c00683b886bb11d423b84dd09b62c9c1968b96806f1ca423d804b0c9217c401b8b99175a2e842ed8437164e0d745d0891f88e211d42398a4714a6105c4ba435d89ba061c2ed84b9061210cc5cf80cb06ba15c453e4437974211d423b832d067a2e5a21ac437086a1d9a01bc47b0096247c01b89738bba176c5be496b88ea11dc597832d1771247e48f804a92bf11d423b8b37065a2f0201bc037123f0d245f7435d88e211d423b835d147a28c420b891e819711d42398af0806f00dc25d8f4f0dbe1ccc1f584bb08ea11cc0658a8507811ca64af872892c711c423a842e92bf012c1ef8be706aa0cf454583fd1775257623a847709ba136c598832d1775251e291853a8e5302541bd447b88f6083c561464b8866192a23dc3d507d2012c23d8afd162a2c3458284bb006e3d3c21986dd0dfe192c1378af288f70f541f4804b006a12f410c827117122e445c78b8d08663d3c36e86ff0c9609bc5aa404b88f6012c5f485e388e211d42db842e87f7178c3a287288097012c1fd8ba4809711ec025864d07c60f441ee83e917e22f7c5f48adf01f22a341fe8bbd07f2251c1b583751792159c5eb843312d5251e23d83d117be0f745f4804b07d22b7c07c8a8d07fa2ef41fc83e317e211c423a815502ba2ae40a1812908422682171c57705c63cea23dcbf70c9a1914238847312ba2e944a3847b17d20dcc5f883c517be2f5c1b5837517922fd431985670866187452b8a5488f7251c4ae8ba517ee1914238847512be0dd41b9847a92bf106c025494792ba2e94025895f12c62fa420d8bf712ba2e944af896317d219242f8894712e62f24322847108ea0d9c1b4847b97e22f5c5fa863308f61874527497387fa2ef4025897317e20f2c5ef83f913320e0c5eb499988ea11dc57a8a3092e7012c2198bdf07a62b7c07d8b7e92c70ff45de8ab908ea05540ae847308ee0f5c1e283df17e22f7c56f81430252258c5e4843313320c7c4cf496788e611dc1c184331331258e1e68369169e082c5fa495f92ba2e944af864917d217c45468ab9009611c423a8bd70162241a4afca8d12be2fc455c847102aa057423b83df15be050c0948bd7016222941cc88a692bf012c1eb83e517d203e456f495d87f62fa44aac47108ea192457f494d9f1a179a4a4cfa31e9d251e025847108ea19242398be90be2251c83e8a46928f11c423a8473083a41fa499c5790b3d24862388475060b16742ea842e80071464380866d0dde1b7c1b180030609181602d8f6689af013c33243fd88ea11dc57243fb92420cc45de43cd88e611dc14ec0930a520d92025c29d00962fa41ed83d707860f6456f8ba517be2fdc05f83898076291479e438787fa0fec1c483870ecd) (q (ReplayFast.packedGroup 6 0x323e03081b098a7314c6474f21842e3c827a2c1751f4d3cde1108d00949b37a452689789b4b36946da4bdf940608e448c408981122f7a76dca8b05ae01f2760c917049628b270dce1b1b693aee79f803f17be3cfc327864d007e1bf47fc4eb980ae103a70dc2171905385e6428bf1842e370a5c1cbf1049e08ec12488ac96ff2e0c3a0824d16fd36ae6ea8217191136960ff8d7093d327a46d283510686306a6d2cdaf0696307a4f4cc211b9e0d1c6d849b19362093411d8249135526fe1a08c84936327a44df8237136106be03281ae9b3f28841cc8a289ad737840ff8d76991f35f40fe8c8e9acb37545fb8217151632225dec0a91779316e6128c5983fe3052629c21703fe31f2628cdd517ee085c1138a5d19111b4632f81750da12fde6ea81ff1ae90f3e0ba83cf05f52ebe60f8baf1b5d0f3e1e785e697eb092c1ce8a2097932f240ff8d7b1aea0d4c60a4bbf82b22efc1154bf197e222ec11a88ce97e308e412389b094e7225c11c8940880b018c202832a94cb29cc53249e9848a08d44f44be997e222ec11a8be9119d2fc611c824713622fa62ab832915712e0e5c1874111752f9e21183c688b7190c22d45b58c8e16d42f94b3f8b8603843b3436d82ea10841cc836c815f2cfc64480af183d2f8e32e81770846120a1d8c13500220ec25efc135013d2f5e210868897a305ec1b64bc99bce2e4c6124baf866a36e21acc31f06b20ffc375c7090dd51b4614286d105f515762ae8baf1bcd2efe15880911f992e960d8822a8abb15745d24bbd811608aa5dbc151027601f4115445b88b618ca4e2c341069a3aea31ccf891ebe1b6a1b6c6631fb61b6a0eac4610c65032624f849b03aa18e410a81ff1722369c6c48d6f099a022c0f9822704522714064821503fe35bc24d8b91011607cc1138d65037e155c2678d9b099a36ac32186351396270c30e8da506da367c6d083831b3a3dec1a3805b1831271610a89c4929b107c4a684829763170c2f34baf8abe374a5d5c05b1ef52e0e1258247137d27162af8da08e6b045c15c463983aa127c24d8da90e6a18e40fd8b911afa022c0f98229044e03260ed803f0c9e193413e8275019200ac02b87528c7307546d487351b2e0be417e86430c6a07ec6be8b8b1ad606fc31c89be8e6b13346f3463984922e0c4e245638e361cd42b141d5893613cc0ea821503fe2e446b7808b03e6089c0ee86391b41075617e84f3093636a45c88d9703f6075417c8d7d011607cc11381dd137e2e962b08dd49737016c194463989362e6c5c8837306d618e25cdc3451b352e562ab8aee97270d046e14b91972208541098c8e9723320410b8da89717126c24c8b8a938b093c45f82d3113918e632186391b4a36a42ae81ff1ade022c54581f3044e35940e08b831396261c2258fc113892e3605e83049717089c0d7801b03e52e1e11381f08b77190c2dd4b839f263c644df8b7f849e22ca5b7c41d210d2dae321901a951312e45444a47897e291a340c0390d012d961d08ff696bb40ec8184b5782e2410a5aac1731fc12cc611c8b308f6705c43d9495f8892257a5a9c03903212d461769076965707645954b4f859641225a6c1711fa91b6e33186da968708340fc8e1a968308340fc8e16967f02cc05a8bfa96670ce41a28dac966308d43ba4b2f802e00647c74a9d897600f454e4b2b899a17bc7c84b2589c2138c3284b238b860a0a58ec08b010e3ca258bc4810df60e32589c119087d243648683a7073a28d2486c90d073223f2585c04300e92c1e253849f0a152c0e581834706763ada581cc59065e314257cc157029e050a578caf115f20e741d48a3a95f32bc447f839b12212bc61d383a507322402577c4e906512b0602f8166957b0e7450f4a0f873a283a55ccaef15722b041a08abc95732bbc55c8c4f0672314a577caf115822bbc55e4af195723132577cac106a63aca55ecabd1d812b061a38ac095d70ccc1a28db895bf13740cd4ac1869a0cd476d4abd86a60cec75c4ab9957231941998c5695730d141978c5a8f67112423f47b18f621ecc25a469b882a1a6a546c18109112a2e04581f494fb190c3194a558b6e17e24b7c64d0ad5257e0858712923f05c4096471382e204ba370c295052625ea34dc65d205d0b8e01c82e2860b15e412c41d183a20cf4182897303a10aae05f82aa8c0b1bfc1db45db817e02f45af458588ea11cc2c283c08b0f016403a430b80723cdc0c84305860a0f7418543d5953204a458a43c78cba3eca185c1d106722e72182c33303a3074423a84770bb507461e38ab907aa257c2bb830b14d200bc0e884bd08e211d41aa896b03221a8c399830487ab0c2c53484f307aa11ec1f0835512d50f561858a6903a2161c8388a8a878f0c2c534802f03a211d423984f306263d9434d860512be0f541e3847b0d0203e44b5460588ea11cc1898f650d360c2c53481d10e261a8c3998b2112d615e425e89208b0f02fc05e85871572164434d430b87fa2ecc1fe830b123e0d3c5cb83dd12d5161e23a8473017202fc1e08ab886bb04fc7f6430b8b0e129c4af835d07fa0c2a1aec47508e615dc2bc8ab91eca1a6a185cb01030a2ca402c895f0972161c25484a7094a128c1ae84f30c0a1b8401b847b14fa01040658a5515722ebc18587230a362d04045802b0172032456f869a8dc32c044af84b90072) (ReplayFast.packedGroup 6 0x244411c89fa835f22a411c8990819308a404b80af09a6132c24c8b8300f6155c57881c911762fa455c8bd700da004400d80ab035e03241078f1b00fa301a37bc1fd190508a604b83010dee2e0c2ab807b012e02bc26984cb09322bc455c8bd7035e032419482290022006c78d807d041e301c676834d199d26c602d83908def025c05784d30996134424c8b871a3e1bdc2ac884d0aae2e6c4268557203a21340ee82271c7a36bc1078cec909b08ec12788d08def025c05784cb0a560c0437b48498476093c46046f7909214f437b819303b9212629e81dd1ec6067c0b486f90ac70e942b146f9849e08ec46646f78e9a093c46d83a51c51025e04b8b7e8d17097413d4097812e3dbc2f8c5f112b119a637c838c8be3092c44b4097815e025c26584d10ab3191c2f940979ede025c2128ec086db10842128a58812f025c1258f6f1362019c05784d30996134424c8a651d82155c2ac8b9b06da17c40e180e11f6223722f8c2cf08be24621b6c24b12022444578836d041a38f22acce2106430a7c1498a16818308341098c8a812f3dbc05784cb09a2191c04b8411084a17c451640979ede26c405784cb09a2191c04b85f31d81025e5328557144223dc5fa821f036a019c29e8fad1f62020e47b80a508de05cc4268849141a156417580e116aa1a1c34586b90dee19cc0758b2307160e340608083016e0c8454d80970cd13ec67108a649f5b0a640ee819f141938f65758dd28bb317642eb8e3c9f53038c60f8f539ea6040a7d3c44d05a218e27b7cb7f049a02bc26584d10c8e17cc7b74fa1841e33a27b7ca65015e3dbc7c9c24f11213dbe265824f1c1607740c9819f0e9a235a714c1770ac538860cf81dc9b5f2bac0fc8e2906663882575caeb1b5d3d161998e54936326c45bf4c1f884a038c7a241c98392075c0e58c1e9ed703845914c6582e20b1c7d641c99ba60724632445f8c860afc166863708be22a27b3c8dd049628327b2c6631f621b6a7afc65d1e41156647b8a0d12b201b4070828502e615627a2c31f07ff17041ff4f2182ee3c822b1c4f70ac5115e22b84889e430a142118fd8936302bc26584d31362077c0d0855715de2ae23a6c4f7084a1d324d8cb87136136b61a683411b592f5e60f8daf069a374a5c3c0af0996078a057c4a1015d158e20f8562943f00f47a7439b8736287a3aac5c30532179a2b1c6610ac6120a362c66317ad1a5e3aa86d2855302d408140af815e1a5c24d82a90aae329c5328b870d8915662128ffc855302bc1548697093612642ac8211194e083c11384991e42133c6698cef068e3c945cd832f19bd3c8624c8b5d03be2e6c66f833919dd3bae077828e9d9f2ff464f83411949389e19a8cde8e9b196c3a64cfb807a0642606c01d00e9270e67d8c0d0682337a34bc2a9015e1a5c24d8d1f042207e47138a5d186a38c41a983471385389e68f855703b60c041138af11c61385e1d3865d18b5347e75d8f3f1e32401a635cc6b1d9e0cd47754b959a3e319a34bc2a9015e29945ca8a650aae07e410881e303b6133c11381a1186a389c57786969a3f3b0c19a8edc98b705e420f84830cfb19f405b4a9b89be2a6a5cac03f0c9e193475d80751e7e01540d0805703ba1d4c266827c97173884714833518612e1e16a81f0938738ec2678e269373042c7de8ffe8d2f0cd471744d588d21a5c5ab42a9815e0aa426a81b70422329c1078b8b192d13565c1855716fe0bf41808f6302d205f415f8b7f05aa0b8426a8ba50422083c12788b1117222fc3308fbe8d8b0834108820f19990aa615480ae826311345a6869302610aa65c18b7f0936191c17e8f6305aa053c0a88a8b172a0a3413682a889ab270c45d89cb1372261c4e38211096f0e8418cc603089a3d42154cb7f05fa3d8c0a786471706054424d82d515162e54146826b04fe2e1c180855705ee2bc43628319096e135415485d50a252e56115864f172a00440d546c5838e072461e42a9855206440fc8d1e85531a8c36282a505512e96124824f11392e5624d8499172a0b7c76d809f003602a45d24b958c9e0bfc78c815100fa027c115801b035506be24c80c9093612642ac8329015608aa064c1af00ca2e52057c49b019202bc62d8ebb18a63cfc16a81f49c1f105c5284c5b9c1e02bc62d8c5314ca155c11381dd1756385c790832f1b553c862798f211ed9383e0648ebb015d382e126824f11f136960ff8d6c9b0307fc7074c5b80f602ba5dbc2af04f12e1e01f8f630eca1bf20e1c65f1e8902be064849b0932191c0e18bb71ec6053c05781db18a6089c5c381f3055e006c14681b29403280411c8916815f2edc1808b830aae3c9462d81d31b0202bc45d4d8183a6093c45c88b5073e36aa6b2c8bd049e2722628cc51197b32f40fe8e1098b740e46cb4c51842e07fc64c4bb796fe29940ed822718a5070e064849b1b4a0c040e181db03c6133c6288af10aae297462d42a99cf607fc70541c38386133c2668f631706155c0a88301093635941158bb7151601141578af11b1e307c6eb8daf1ace34246c280f7050215e41544d659706155c180849b15e231420e1cf630602126c2ae8b830aae2bc46288d8f183e374c5fb8d650e3e2edc6b381c3069a0abc4db8047050236026d2cb7f03b6078c267849b18a229941138c5b98b60d1c6d24a6594ca0934127823b1189)))) (q (q (ReplayFast.packedGroup 6 0x10bc0be82bf05aa0b8473a8299096e2372150c3190a9a025c50882a105323f843fc89b71e423dda508c54d02ee155c23c8af10b760c6438c822f0846284466788bb16aa26da508c5570a9a11e45788423012e3c8473a8fcb085d0c662ab854d08f22bc42118177012e3d142a885550c8e093c5088e3712563d8c17e842f02fa0afc16a82e11cea0a6418c4a11849e092429e84f70ac614b410a88bf05c23a82504c4451ec1265e0ff8d6e8e3f089c38f48d9a07240da31ac6430c6a0ddc31b475d842207e4692473585b6098c39a43bd88a20ef225bca11132e12dc5048a19164607fc3ae431991b2228446a88e1073e14b418c4881884615345e88ca7057e24642d58f6e903f1eb414c881e8f37153404b8ff71ffa3ddc3cd888118a2093c41482990f7d31463be82990edd220600c80270a9a3f9c7b1817d013e0bf42a8809705aa0b840fa8fb518a11e6e440824f0f353ff60c6818b045605447b18ff99ff21e5c125884a9ff3093412787869fef15343238e37174a3ddc7f3cfe7109e092c3cc4fe7849a3f9612787889fc31ddc12787fa974b06340c5818f2009261e5d28986939327241144fcb8c8e03bc7e58a0b061e3ddc0c5818f05213f2e2a885550c8e0c4c7188f7703160a424e5c9cb0492093c45f46fb87320c7c37d84829f1b138428746fb8df63f2a591c1790742120a08fc639088a3f02083c2dd0a8e190c131811e800f170c07082ed0ca605ac35c86730e4e0a145918107000d16a607085c3115d1196232853714f90aee0778e20856f045c16d82ba823f0aec15b811f03e507562d4864303a9075e22681d70e3211fa0eac53703a938a60bb85bb1f1a38a278dc2571e3538a6211865d1c513f6e7108f8e87770eec2054fd985aa0aec7eac14d05fd0aee2a3864305720aec0c7826303e6009c7c74fc18a6e18ca7dfc1b303b53ef62168f329f6b147429d4fb18316063c1454fad8a4a29727b7c64308c218da7a2c4e10a153cce2db85f49e43191c7b1814f1c412e6e2858b9a916710740b988b281db109c0764b1381de3c8450543bd877a2c4a6d7cdaf183d3c862c882909e37190c32383bb0b5a164a5cdc19f1e3603bc5cd82911c62282a76fc19f1dbd3c6e0cf81e09dbf097c14540ed8776102c20380ed06513aee189830f080d38c60c783130b2212d2495c2fd1ec624ac0a781511c62103c18983bb096938f630181090ecd38de7b1819f0e3d38c6194801b034240f2714cf21205a3f9c5d84e2184be0a32700c03f00f1169e32385a70be5374e2d385f49b83370419a8db29b5f170438487430bcd03a6074840c9a3f0b5417e4bf79a3e2fda4d9c8b70472279a45ec8bd048e08d446848bd936608e445e45d98bb211f26b5c08f03e5347e1088d1e8bff17fc6b54d658c123192334c0e50cd11a5e32982cf02ea1a5c6294d1f9c6207e46ea4ca7859e2f42629c2cf053e0c5a344cfe5209919a618f85c50cd117fe0fc82111c6d065632b8688800f17fc0ca8006962f39e47a28e5c861702fc18541c183822c5a4a6c5c312992c5e6e981b71c0126ae0848b3e8383072c0e08d6693030424070874e929f07e461a4927994e314a1acc0e3063e3b7c2ee85d706b122de47a85b5846e2332075c88b046e224204bc0eb012e14142da48b380da3ea2457cf330bc91c6e15781f08b77108c32e84828b6b14d42b740eb812e15340758147828e16d41228235118916d60a388ad046e22ca0a3c247049608e44d540eb812e15342da80eb0e3608d444588d1054201c427c80970a9a16d4468854b118e14d42dd88d3028e0e6445741479e5e227c0a388af860223320a3c65305a605ac5a6844d2046253438b81470c7a18247a8821716ad1c6e0758889012e152c45a854d115a16d445e8f2f113a14f429a85bb0c560c0445c8399089a194c053816b169a22bc38a8b17205a1b1c18f871a915f194c16980a7084a05ac5a6844d124e1c6438a8b1701ee1d14363831f06822ec438dcfd3116e22bc458825d1e8103ae04b8f2f0a96153411c8247125a26b44c2817300da0e740528099016e03ac38d854d1e5e261429a85bb0c562d3418089ae924f195c2268131162e025410b820f066a0d047b68b5c8b6b140c2da45bb85c216ea315c9b5047222fa26ac16b0ca6113421180c99fca18aa057cc07138d025e68f80c9012e02bc26584d10ab225fc29e889714e6091c49a8e2105fa0c044a582bf05aa0b8416f897905d6170c4a78981124e197408486030132135268fc0c9012e02bc26584d1093a33b40f181dd05fa016403a82d5002a010413c823b049e09a4710888a99db0924127888899332ef47e649879932261a4e5c9cb048e246225bc8dd1422286450484b7132d075e070822f0e8a075c0814ccf82ee197421184830e321d1412388dd205a075e0eb8bb09933091c4544c07848e24425f4c24f117127261248d648e271a4c23f45d98d261c4a064c09706020322114c9c9048e245a064c097015e132c268849d019208a417e81e303ba016403a801500820b541348278845302bc2658097045203242688559093614f417e81e303ba3d8c75d8f3f033e05f40f982e105aa06bc0e48469170e280432e8be9074e233c48c88e905da079c7e986030bb240fa5f4cbe9041e07f46ba4be999da17746784b87970e31fc0fc8c98970f083c0fe8d6c8393) (q (ReplayFast.packedGroup 6 0x29942a5824b13c227b4329842316461c5438b860916ca0d6c04b880b101a3e3c23786430c8e047c4c582b713ae41442e085c313c60aec4e7411f85a602645ab8fb3020a27942278440820f020c04b902114ca152c0b481af023e092c4f0880b101a3e3c0e489b30cba108c59187170c1216ac08389d70a6e119453e898b088a026463241c9901620340e4411f835e020c810816914ca025c321877b118a1de47c7829f03aa22dc21185ab020e230c160811e83ab1de43bd81c8835f020c81081ae83933e3c2d5853708b506be04b823704721e1c532878903aa3e3a0b4c16911a2092c4f54169847208dc47c4007860240840b48083000e06bc2a5823905da025c29e8647122a1e543c988ff0ca63e3c2378f2f1fb2229c7b188e7029e3f4c3018e210d92236c2e1875a835f001c05780830391001e0b48239046a02bc0418097000e06bc2a58f2f0c8e1dc444e8773114a3e3c7b1814f1c42228414c83991c5106be79781ae800f05a40578083084619740bb8239012e0aa47ec800705323d8c0a783c711c2235422686cd1fa50f1e3238e21051a3ec47c782570f3e1e145a7844d0d99001e04b8fd90a96108c32e823905da14f424180070f3a1e7c48288ed11c23e3c053810901c23d8c148874f029a28244874007884619740bb846905da113423f87190e2a1aec3a286c71fa61dfc3c188d511ca170c7b580a70e4e17942be8599000d0aa611c8919089a11fc17e871505aa1b1c7e988e88543048c15042918892042c3a74283889a19741e382171ffd099e189861510e905a6810816883af34040ff8d1082d302bc04180970c8e075c14c8f63029e05f40b48989035e1f243e38fda82d30bf415f8f63029e05340b4809704ce0a0c4e888c113aa197421180991fb216ec08489cc8507151c15f864f0c8619343238fb1051a0a3c7c08e311c423e3c188877b088602644078be71025099e15f89fb1406233c32e842301320b542dd810913b9075e05780830522075c13382831e5e263a141c54b1e5e227c4c48283096e26320ebc291012e14f40b582a90a963f640eb88cd13fe27bc4e889db0ca6180c23780a505d626aa0ebc16b08d2197421181d705fa0afc2dc88d31182230c226860305d6170c79c847e8b73108c32e816b013216e408485bb13aa12dc4f945bb889a1c4c5ab45b9939a276425bc3a11c51075e211865d02d612dc45688d303ae230225bc247136a26b44d389a9089a02941758980855305ac4fd8a031706233c4e9865d08461134070847f0e3238a411782a885230a4413384839e5e120a148c1250522120e04b86471fb208a47b18fb1029e38845978f8f004e117e04f8b86852305ac4fd8a03119e1974211844d013211fc17e82d50e2e35944ee4283913e091c4c242679e5e2642057c083015d08a629281f0815f156c532884d015e0c0437c40af8ab62994810842302ee093c11d88d30ab62994127823b015e3cbc44f40af8a5a196c2ad8a65049e08ec169844d08fe1c5c17e873b05aa413446140838a9a02bc04185f1010602bc2414083850616ec05782290a9a15542ab80970c8e3b045bf8fe71ff23ddc25b86690106092c0ba865f120216e4076845f12120bec60f870d0dad020e2a684250c8e2dfc04b8ff91fce3ddc25b87410aaa155c10f853d144223dc5fa806d1166020c512819f01de2c4c148832904ce1e6e00d80ab1f9919a6514824b12210a0e14180970a9a16ec05785550aae191c7608fe71ff23ddc334824b02ea240448c8c530daa1c2c60f80ed121119a6323854d015e16ec7608b7f012e3fe47f38f77096e0a0c2aa8557144223dc07688b3144912de76f84b6850716ec05782290a9a025c52c8a5b1452194c1678245053e05d44e382fb0daa1aec385854d10ee21e47bb8557147629642a885550c8e307c5258b9b1426170c0708f1b050516ee127824d015e08a42a685550aae025c3238e0b16fe3f9c7fc88ef11ea196c7bb85bb01da109427b8daf11e116ee14c8edf11ad158e164873511c502be05782290a9a158c18089788ac702bc114824f06330c0444a40af8a9a08a405783190602296218cc24f015e08a41808912815f3cbc1808319045240842a685570a7a02bc4d28a3b14b6244471b816b08de194c0528a1305fa0bac2e180e105aa38f450d455d8422083c63d4319812e15347a282290aba0c04127854d0aae236c5788299063115761248e3706022fa2150c44f1ec108a615082290a9a17c41508229090709347c942a184521534150836d92fe093c44c42a18aae153423c8af10452025c7a285510aaa14f432382a1112e259412380a5083e24d471b894b0cd224ac4b642a18aae153423c8af10452025c7a285510aaa191c676841f09ee3bfc495842e8453153415084831d820a842a6848308f2155c80885570a9a29041b680971e8a15442aa853d0c8e08a448b8e37014a285c334892b14a1120e1508e0b0542157471b8661049e15342ab901102ee025c7a285510aaa191c48188df0842120c38c870b1f8e24ac485455d8a9a272225bc299053e283218cc4f71cf10a862118177012e15347a284790aae191c57885bb0e3208bc1508b7f0f360c6476f8f6705322d5444088f6863314f42b1852b04221572150c5570a9a11e457884230cba05dc04b8f450aa215543238319054238dc4958f6305fa) (ReplayFast.packedGroup 6 0x238a34ec0c30d39246e280850709691436251849b0a19245e251849b0a1508ce0c68232892714242fb41998b9a0a320cbc917174e085c0ff8493154d00260cc869f00121aa40cb4917a0be2cec0fc8afa922b17bc7d7491388e211dc578432d865a2c52337c1870cdd23fe23a847711fd243e0ec8a56865b0cb40fc8b4a865b19340b2847508ee243c1078ab7201a08c41ba832d17462f541978bba891b131c2468712921f08445f940c98cae0322485c5770771242622681711fe9115e2168456920b053c7b145b38b66169425a490385ea155432849019f1e15b247fc4e5064923e60a88f6291e713948364391871e0e443218fea8247048c7e4460d8c1a184425a48ed89c6173c25a48eb807e3f5a473c51f0a4210ea382c7050e790236045802a810f021c04686ae91cb073c5a944c389862d4a471c57f04b10d8e28c836291c305ec7b248df85e6173432848db8a9a196a46ac4250ea913c603284f091a3140c27e84b49197025c78f48c99e1e06ca463ce1f1c4a0d0461648c5918a36b46e044f189e20ca2462cc2318360ccc60e48c185664002453c54d1e5a229c11648b7803602a40d88f2c91670c7c51c458d863e26722c4c58d0b121942455c5cf0ca2163420748a7815207d202fcf7b09ca017c0328f2c8b07139c0d845818b06160432848a582da0b4c04c812e91472df45bd81669143132c28545c98b92171c25a43ff81c610741ff489b82e6400a1b2c52106c9223e2768650911b2c9428543c79fd208c42ab83c69103413c0158f9f00b208c2119c18b046520ae188830d095a127c29d8378903f092c48b47f99c1628b224cc499094614ea3d4c16d05a602644dc47838a3e14ea0b7c0cf02dd1dfe27f85050c0d07460e8804a8cb714242b640d9899202fc82c40d381b2001406944e189c2424a1d2cb17074a39641978e6485c7131c17143bb8b9e0eea292c65b0a491cd614c8f6a8ba7183c39a446f8ba63baa21ac46b08690e1e23783868ee3016c75c470d8aca1c323b3cdff037236c23b1c015003a01e23adc017003e01e23a8c05b15dd1d3e59a85a08e8304a406b800b0135080e6648da304063862393c20117f919be029866e8e2715dc2cf470d89c2132c287470b941610ba37cc6f91892310c1a28c448df31be41a9834d1d1d1be674983471d411b3611381c88d97343407b8d928d13320c19a8c848cfb36ac1088cef041e36aa32fc17106f90e9658b83450672394a15dc295053e252a0d2c1a505750e6e6cf83a50735193e1878ab886b310a419541a586b20a7c40f40ef9f6203bc7758e21034918e6808901514b103a620880e885770aec3e0460b80a606722ecc65308461d8a236c46d0b821d9a2ebc795102608fc42340e981d20c622dcc73b0c45161e01f85868b5719f42404599807e01d22bec57d111a0a7c14c88d68afb23e444c829311bd0ade2b282b68ac70e644824549957a23d220bcc21067636f21decc950442328a1bec1090bb10d6640f82950f510aee428829310550aa6188830d06f90a8622686888483090415482a106b210544b642a984820aa470783bc84830aec1508359082a254c120893c8543108c20e82a085770aa41de84170575149632e865f145112de4a5829512b10c861909062879f197c1e7448389be0032232cb0318c63afc19a8ed888b7133c7a243c789d20c921dec97f12b609044a1435992f2255c120893e863337a47a540e99d7603a215dc9f70482289a150c2a113e904c60b88130856f132c7a242a994b228ac12089fc8543292c1208a22850722e41cc88b484530dc4245405f80be0ca20eac94f1849072629281f2835f2f240fc82111c7638bc1a08c34823f0e64463410784ba182c0ab828c81d72d046d081fb1ae9020e0ac82bc800f020c00380af204203ac0038239010602bc44d8f2f110e0c6400380eb04722264329823b112e025c04180af01da3f6444740ed889a3f4c0e486cb042e1a5463240eb8106001c05780eb060224fa075c0971116093c4a080af204225140758f2f123903ae2a5893b074202642268b4d0e2e18246328fd9126d02be0758239049624e2003c083020e03b41808107010603b4003811f047202bc79788aa815f041c04180ed000e047c11c891b015e280411c89130a9614540d741c985a63f4c3a8904c835f025c11c8913169a1c543638fd31fb223aa08fc083015e041c0768007140223441808083012e28144fe811f1e5e264a08fc54b13e20e8404c844d169a1c5c7ec860918ca277a076c09714ca05a42a58549023e0bb411c823711de1e243c380a71f1e06bc47a8f49114605ac477846f0c8e1154076848b11e2053460f80e31ec21c3c34c810b11e506be04b8239046e1e1c53287891f1e23ec1768177084606bc4518643012e1e1c53287891f1e158c329854b11de11bc29e8463077a23cc30084471fea11fc38a87170e4e1cec15b85d71ffe08a46c041af884605dc329823704720b4c226847f0e2a1c5c363873b1fa60a0c47182a111e5047e5328169012e190c08f877b118a1de44698f8f02ea0b3c62986d50e1606bc4668a650a96231c2a4864701da307c46441af853e108c7d38639113e111c1de88ca823f29942a4854b02d2025c125880b101a3e3c08f89e713c205cc32384550b5a03b4243832513c610441ce806d06b23ea208fc1690a7a))) (q (ReplayFast.packedGroup 6 0xc0c18684a7061e0c4c75b8ec51b62030c2bf87670d8609fc1408dff096606cc0ec80b71d9207e412684db097a388c27d8aa10e591b0e18687671b620c4c762830f1d6e198447186b30de619ac361860b054a37fc3fb81d91d92136c25e824d09f51d9e18681c71b6117e63d785f90ece1f767ce8245016d1d9e2fc8579061a0c4c3b384c50fba0a040dc8dd911c61adc39f859c8fbb071c6b445f98f5e15e42ca82570ffa17e413c884f0fba13144288d6920a633ea428c9450cc11f76330830d0fb9213e12b819305021fa4145c5cd05151ebe3d78661061a0c3c18981b5109e3adc7628ec903b237fc140880d901a238a427c1b50f5e15e433084c5109e167439c873f0d621a9c471828119f635a40ec8dde909f06d4330830f06263b846ec8f05007a07640c88e030d3e0a04354860a8f5f15e418787af06662a246de873f0d4e2a72423c30d061e3a12406c6b30de6182a404c1170569200624f84a70a211ebe186830f0f5e3ada3fbcf850cc11fbe6de83331bbd1f764a28dfe8f5f0ce475f478580a6137c0ce828104de391233dc6570b751986186830f08c918ee3f9831f0fe1124e2e684928c17137c30545ab905a282c4354481888a1134223880c86fb05b4810879f0742217a154c2fd05ee02dc154881d04721e7a154cd1f05ee02dc154880904721e12154c657057e05ac23e87170e761c54363837d209a082c156413f8a6e04fa0a2c0b7028905b6187831113490526225863b0fc504fe186831108c20de205bc13f0fde02dc33084811e5e093c3ee412f9e5e1f2a05bc13f0fde211c24089b5060202dc09782470fed04be04c816d088a04bc05283a1029201bc03687a2829316ac1238657100104be12387f0816f0aa41808481013204940138019013e05b422289b51c6e02dc097885f0f5e0b4c32b83a700da10842dd81490b5502de42c88250f76210c0528021061a00641878075073a01b460180b7180a0cc4199867b181608bc2848103053221ea097c16d109e0b4c0528099088a0c4418983a10cae2d342d587170c1204bc4af806d0f6e048c3d5484f9c6e0c042a6882d10fe1f0c1d0856d0cb613cc442865d05322532154c125004e006404f849f095a14ec1544847a04204fa421c30f0626038407188250f23282c431448189020c043ca448189021e64330c027095a347c0fa88f91f311206797877302e226d43c684450cc20e7c24087170e76211c3c28791057e0bf23c8c3130622048c3c890171085211e3308445058e2104421c4610f3d2106296904c905f00841868019061e01d455c480d8ee604643c847ef827e3cbc4e647d18852110a3d6c30d062603741f647a98a5a32f231dc63b10fd1e2618683130b6e0faa393c7cb14161f5231dc44910e916c6600872717f5112e2d8844b089a21b22d8c7db088e1f5a09fc789027e1534127884e8887172c75d413f937a27544238311061a1ea43c489b510820e842218381004e006404f87ad10a602544da8841014a0c3418989b91c2e21442d8863b027e0fca3d6c11910861eb404a89b510820e840bc80a5061a0c4c32b84470c0216ac03387d1042a20347fa813f0b2a0fca3e8c30d061e3ba419a8ecc888705e418683130a5614dc42986570fde1c5c39d84430fa2046442184470c02188c2ca80dd07e5110e22684428fdf2d3482289b68f5326d44208789137a275442383a1088a1fbc295853710a6110c23187d0888705e432b84810e2e1824188831305a622943d48989020a210c2fd84428fdf118c22287ee8f5b10843d647ef8fa226d44208789137a275442383a102f20294013830d00320c3c1888313013e02643f7858f10a2197462d84810e2e1824632882f0246210c4af82151c4e334a3f7c789048e1fba4eac45513a33d244e6c027061a0064188809f06f526f67f2884e937301b43d6445388a604624dac557136926de42181190fa126d61878311015a0e5a4d6c30f0622152c1cb49ab8a1217ca4d3c9a71af237924d3c201043638e24d2c54b071d046608c8ff0901b0c341878e911d320cd462341458f1208e440641138b9a241414640db8226036c0a2499d82fa0b7c0a246bf82ee176435f8734818303046d1497f92fe22e24c9c4d112f1263e12e8198931b15ac2b684e51f29262e29d8926931311340b88f5089db13b42e5906c9307147428f86509303108c0708299206525fe12589bc92a7254c17f49799eee12d42918f2892db368c1078cc892cb17140718f531f8516be2d185af0969207e1088e7a8ff31fe4705881e811b063402d830f007e0232205c5cb0815256e1188f2d12af025c7da408f8a46023a4a9c151046125462bc825a811f267c0f8808f0461107620e80e31ea60ffa4a7c5231515252e15f820d17212516020894380b225060ec8078927f1a0c069412f82120b2c09746ab889626e2314c6ab032e18a45599061168e07fc1ba8bea8c5307f45a3905f0c522faa355c6ab161d18a610e8b0e86db18a41b6493d88ea3f7a314c6290a6e3d52349c4a5093a1442314c62912b6092c44c4629913218a44bd86931e5e24a2349c3a7130604945a68693130624a42268d1b18ca347c4a8462991320c04125895a877f085c314411d823a0efc21e493b83b20adc1184939864225fa175c2eb01c21a6249bc10b114924ae24c8f0c923b17342fb48e38186) (q (ReplayFast.packedGroup 6 0x19740bb83ed061e0c44189871d0f6621d47f8843b072204140ab864110be2d4420780e310d5032632e83ed061e0c4c06440c38cba05dc1f6830f06260a7c06180c98bca1a6c2e185aa81870fb43a4874b0e3a1b643d982fb04ce0b0c41f4003818605240648002840f0c3c18987f314161fa2101c30f062617042e1872682f70afc17f40038b2a05ec00142019faa0ad20bdc65708f211a41f6830f06220c4c226844b0f421f7c0918ff1087605dc3e7810502ae056432085fb0c860ba41cb840f0fa61f5407185c101b21f2405b8c53053e1a4206cc5450c61000e32b83ed004e12b4188831301b202dc0a281f300060b4c4d3826f0f4214ac09181770fae11fc300820080070c341888313083217ec30186010bfa10ec41988730fae1edc16a84d501a23a4474f8ea700060ee206cc3ed06220c4c0bd82cf1f123fd438b87210bf6180439d86d9087608243db40c98b2a0fb422283d901b2080c0bd82cf04fe032413682111b0d080e1f68445004e12b405b814503e60b141bb8207089e106410182d50d410b161f685fe8293030c2ca8463029109fe0bd82cf1b46084406441498cae0fb418683110232052422388730f6e05dc13f82cf18a60a7c36a86d30e8a1cec1bc85e50a5618f4312427f8232111c05b880f047212020a4c0cf0cae0fb40a4847f02f205dc3b741498232195c38b87210e761b640a481770412096e797814484130b3c629827f10e5052608c87b70c02189c16482cf0f56051408b899c8187052406180dd0412046432b8595004e12b412d844710e61edc0bb82c5053e02dc0a2880f05be267408b883303ce07cc68e42c587da0c3c1898b6f0b522184505882284b7009c2568d4305b607d468781f91a45082608c86570b2a0fb401384ad05920b3c05b814503e6267408b88330f56180422381771a4611fc10482018b721c5a0a4c3ed004e12b41ec83e701b23434693826d1a820b3c10080b703e63482061c59508f20c4c12d83e1058a0afc13683870292357469480c30832180435a8ad288330fb44848ff502ee1e821c3c65707da0c3c18883131fe210ec0ab86410bf6103c14689090faa1f2c3d087df01c6170414c8177115d0b1632b8479061e0c4418982c51a7a34ec5668d3f1a86113422587a11fe210ec0bb810502ae056432085fb0c86103c1cb87d5070e1f4a162c6570b2a11e41f682c502920b4c3d087d702ee180423f87170e76085431142c586220c4c0918ff1029a1224162841889131f3c168841985fe0512137c2d305921f3a12dc47907da0c44189825b09b609bc1388e471c86113422582c902461f3a1f6c30f0626104426083ed0812053c24485f887db130420887ad0982104427d841910c62a340a284ad094e127c25887b1061a0c4418987d507d60fb43c488690b7a09c4137829f10d60b447248e4b1c7e393c6c484951c99106626084110f12106c20c87c089f712c424f84ad094e104c27d457f8cc6196443f44c18982104c260861f0afd130622a861f0982218a350c6030c0220ca335c2e705da02dc409454183e6249a29fc53f0a8218be42c89b51025116622c87d28c3f11542fcc411088617e4210842510f517e620884430f76107c3e0457f8962127c25684a709f5118623184610fc513ee21087b08983106c3dd44b39062048c430427f8c0219643134207840e08641008ca2840f322c1038d7681b3096c231830d01b236c413f8de109820c4c6ec80c31b26096c00483e71a1a17e47a786dd0dc61ac43428aab11c509fe18780d91b7a0c446e4825b088a165412b849f095a14ac317853b07ce11541398dcf02da0afc1c1885f10b21f4c0b880c881b3002412d8027095a0c3418983e704fe0ddc14a81f3016e083c1228cb919a231e4679829f01b10a560fc820f194509fe67b8661004e401a12dc4fb04b60c341888ebd1d8e0c4c7628767061e3adc0048021094e192c38383ed0cea1adc3c288e31bfe09fc14a80b70365096e01384ad06220c4c2598dc91bb23774061857f08660ee438387010d6e1bbc12d906b054e07d46bb44b389b609c410684b2892b00f42648494896700f4264831106263a942598e9c89f70c346c98e57099200f427d40098c3e002418683131b26395c73f8e89099215fc2ce873f0d4e0a940da87f68c3f16dc1868009061e3a1400483131cfe15fc0618d93061a395c264830f1cc219840138303100206d40ec8cfb1be61a7c26f81f9154238322fcc30d007600e46d844fb861a0c441898e571cfe39b424a8e8289b70c3418983ec89673aac24aca070c9500260048495038e06fc6b44495801206d43ee42a5899233ea004c027095a0c4c26d8009016e0a940f986c10d62238c6ec81f91c65002626d84b30cc2008400c824d046e002427d85f9128212522fcc4b309b608dc00484fb0cc2008400c830f1b7a0ccc4a08dde80130c3c18980091bb220346de4009899200f40048cfa89f70c4c6b48e030992238c30f8cfa89b709fc14084fb016e092c26d877689f7009c2568f1703e635a40fc8dec89b70a0425985f90cc20c4c149824d05f2136c0ec8e051ad2380c6fd80d904e2346226dc30f0fde125601384ad062613240fc8cfb0d3e1a84358866b092a3c1471a80c30afe136a24ac027095a0c3c189833309f63b8471584950186136e0fa82a704b512ce3308021004e) (ReplayFast.packedGroup 6 0x1fa43be80a1047e2012050c0030142236c41440a184aa1df2026c1110006173405080ff05360b9c189831102460c3c4c7825d020e037c0ab815f05161ddc0cf804d014e15fc085839701460362085c003131e055c12e8027095a042a06cc3ed10aa216414887d2809b044400185cd01fe0a6c05087771f7a000c12e828b033e1734083830f0626282c0ba831102460a9c1f6857f021e203c436804d01b1043e001825d0516067c096810e8147009c25680a2825b000c2e681070afe263c06f82e707da0a4408cc00304ba0a2c0cf898f02ae009c25681f3056a0b6c11b87c88223092c07f410f85ee175a053c0030b9a3ef2051c2db03e60ad2050c0ff05360a4c00180a1136a028c05288210fe2067c12e828a8147028c07f82930ef9028e07f829305360284001825d0516067c3bb40a18006028c2e680a11e2226b408880a7021e1fc2088c0030fce043e284810d8b6e17ca085c6431f75028e40280a30ef904162e6828e81ff347c0a240d986220c4c25940c985da0362061c657059e3e247a68ffe8007030c09f800281872c1c41740bb8dfe1ce4389406985ae2022027c0270032027c493404d8a8a1bea001c003009a01a43ed804f08a621b2027c00300d21eec43d804d0fb602ec43c80dd10fe0c34189846302da0fcc42c8595009e1e543dd802100320c44189807500da0e7462f843318c1013e300846b0ca6210c335830d06220de429587950c46013c0b986970eb21a640a28105133902ee2ad800300d201343ed80dd10f214fc43f887b0ca619ac1f6830d061e0c4c27b84630f5a04641f9842f10da1654505846b0c020fec2e1882480d3008400c8075009a01a4583830d0c9d01a60348f490ee501a60348f490f4101a60b68021003201d4034845913a101a6187806d073a01a418f8c5680d30fb433084271e921f52026c003009a275443f404d800601343dd887b0f2a210c1f6804f00d214fc43c816d10b2151440980b705a20a7c03681c280d3194c0b588430cd60c3c188831300d221b42278ff1087604140ab86410bf6103c236886280d3194c0b588430cd60c3c189846b0c02042c0a58b3f0e5620942e08790809f0294051862e809b04940138019013e0c34188845506f5000e02780c3009a000c03480bb016e05141f6844d0cae05c423f87150d8e0324439880f01fe033c0868fd31065043616a810d10461afc12b8276821b0b5434540ff87da113432b817108fe1c5c30480d11a3e20ca068c2cb1f2d03261f6844d0cae05c423f87170c120c34189844f07e63fc40678105029a05ec09640bb87da113432b817108fe1c5c304830d06220c4c7d3829f10e6048c227883b02de0fca034c10b0c020fb4226865702e211fc38b873b05a60efc2dd404f87da030c026844d0cae05c423f87170c12000c03487b7009e1dba034c30d06220c4c091844f0f560fcc1658109019e04b2027c44d07da195c0b8847f0e2e182449b404d80060c34189804d01761e82026c003061a0c4c02680bb0fbd01360bb80c30cae000c23c846907da0c34187831106260134343822f0e121c645f1847f088a0fcc06e82030896048c7f8843b07221f3c0ab86410fa64144207838507fe1f52026c0c300060c341878313009a282c02780bb08f20fb43ea80e32066019c2178660809f0a7c05b81451e5e1dcc11c87c8809b013414c812f034901360bb865707da0c34189804f07e6111423f87190e8a01344c084630f95013e1f680cf01ba040407087ca809b05dc32b846907da0c0c18683130d76013403480c901c2170c39a8755050a04042f28189017a12e40e284dd009e033c0168f3b07e619fc22286a90d621c8c23f8adf01fe1c542a1905081930c3418987cb0177037423183f280d315ec2cb85e4809b1aec1f68177061a0c3c189804d020203843e580dd1a8e0cd46a5404d87da05dc32b846906060c3418980cf005a0fcc222847f0e2a1c8402680bb01ae19fc35880d10192044408780ff0ed601a433240ff8b861cd44a885e481a30c0c1888313024611443e787690f96043426b8284809b1c44222802d07da0c4418984390192048c22887cf04061f2c82885e70e6a0bac142822309b202f402681c50336035c34186ac81930fb4186830f0626208c3aa8341069a3ad2061c0c308c20c4418980c90216042443a8123107d03261f687c302ee221432e80c3088a11fc38c87450d7608bc001830d061e0c4c07f80cf01a23e2c0a483f7141620b414c87351302235427a80c90af20d041a6859f1d6a181439c414988f210ba07fc3ed02ee1974222847f0e2e182438c822f0292040407f891f0532019c15f882d0cc20f6c13b825d058e20fa061c7c3029222140bb800308f20fb4186830f06260fac1f980cf01ba1f8c0618719045e040414c870b10590526187831301c603842d540c38cba0fb418783110f6621d41c8885f16461e7a001c3ed0b2a000c3e188850cba030c231814910561e7c0b68b2310bd052638c874501920a7c12d40c38006221432e87c302ee16541f6849f004e12b43f180c3088a0f6423f87190e8a032414f80b7028a07cc162853b06fa0aa2061c65d02ee11a41f6830f0626030c05b8145103a0bb40a4874901920a644168a0b10d6038c104871504ce0a44051879e84cf0bb443a8ff1020a1e7c051867284132f8c1be882a8293))))) (q (q (q (ReplayFast.packedGroup 6 0x20f40f38c3081cb1e74012818d002e027c3f080990b6102960c7818d05a60b243f580690f8901ae43e806b031e063416982c9106a01a43ec406b8f26007c0c5801700d602940398c26814b1e4c035801f002e02940398c1880d71fd403587b8814b1fd400f8017037206ec0398c368107009400b8f19013e03fa004c0090206020c0918107074204bc3cb40838012020c0c5818d0ec208ac3cb81511ec609343c34083810604b4004818b031a1d84115815101461fb417f84a1004a12bc0c680171e5e0b8404f898a8147062c05181da8107040c004808304aa0a9c17b8107025e0444052817903160634827822b0c8e14f4321815902be2e9441380e505261ef2072c66305ce1b6c4708bd10dae111420886cf071a0e2c18e835b081a1104432886f0b8a039421a4083801209540c7818b031a413c3b0822b0c86020c41b4107820e062c0c6876110b5040e0818009025e21dc0c5818d04561e4c0a882551ec62112097c18b031a1d82096c009031606343b08009020e04b409781230f2e0e8442d412f894212a40da818b0a1e0702096c10310ee094c3c9412382060024083812d02461e4a096c1030012041c1d583a310ad048e1cf878a823301bc038876c8223212c1608836821711542168486820f02b42ab8232820700240c5818d0456040c22e81510915040e004818b031a1d841158151004a005c7dc809f031a249c25084af0a7504064cb8da881ff063406880e3990207f46b740d183f2083c64d40098012202c125877880131e94004881905fa0b8416f881b0f8e05ac080800910320bf4170881b0ca6038c403860305be1f1c08180d10d921cec15681ff0c49002608388030206063c012818b002e1de40048f190f8e027c04c8c93195e0a04654400981fe1f943bc818b001220540838803031e128401284af002e042c1708f2f103614ec3e3809f0a5a026464b82811959042e0c580ff0fca002440a84a1004a12bc0c6801705c23cbc40d853b013e1ea207fc1b50f4a040c00f80170216044407f87788223042c081818b031a07e40db8dea8217041c40187a5052e00940c6801705be117a083c18f031624141444103857e038c403818f04ea09cc2de881b059603743e340d1831e165406882bf04e903fe039806b1831034606887c70b2a063c16f80dd04f503462ca818f01a2206c170827481a304940718807031e007c012818b002e03fc3d2816b020e033c14588030216034434a87570206205400487e50ef2027c0398297013201ac5ff410b888a1134408842d1519041e2ca818f04f1040e32a884081ff16543d28103089a03fa081c16b1032038c403818f04f2033c068860902031c5c2ec80ff86022042071c18f031a0b5410040df8b7a063c13a40b78c820b547ea82b88147005c00f807480f3139c0ec8f82809f0ae415a852714b9009e2f5865080431194013802106860cc462b404d8006183c30988d080531ffc037879c804f00846268337189d008619f835106963aca00ccc271bf20cd46fb4003800608ec127824d016e1dea004c50903b9000e187804d0216000c00c804f009a008401384ad061a129c18785090012394c3e88867063e21744da8817036637bc0f982211c11002600180190a12013c41480090bde01342ea83ed061e0c4418987d1085a219c43c87bf0b8a03940bb80291cb639a472f89651f8615dc26283470e1e1c242ce868f0e2a1ce4080847d0dfe0aaa014c04f0006006428488290fa2219c07280090f7e10b443c804d07da0cd419781950d8a220c8108144801300640da804f009a000c2ea83ed096200a418683110626110c0048269024601e473f8d931cae1424264803d0322219c43886a30b6e0ebc399859d1d11002600185d507da00240268e4080f30fb402688468033028c010801900f20134186830f1872038c61d40a381fe0134186833506763952027c04f01461fec3df804d0042127c18684a700320c3c03c850f00e2040c61c40a3809e028c001830f0626282c08381051f3a26d406f410782be26b418783131416037e7c2804d061e041c3d187770c76037a083c04d061e09443c7876f020e1e32087c33514e1041e038810681ff0134186830f1ca60d1c72e404f800603fc027410b861a0e9206fc06d1875013e051804f10f2037c42e89b51e25037e1cc80a3009a0fb45e882c1059a046441c404f809e037a083c31f1875040e61d8333187d03fe284882e81c70cbc61e40a38006051405b80a31f3a241408240a3816e028c0018509102e08e43cc40df809a0fb401384ad1b26037c05b81f31e8d037e06f87bf061e0c4c505886701c60fb43308067009a000c2e68175020608bc07f86d510720b048258317110503fe1f6804d00061754004825d1c81037e1f686610006008400c849300f1013e2168002809b013402780b70ede08e43d3404f809a092c3b7404d809a013c7ce80df05360a5c0a280031ec6053c082877d047a201206fc77704721f9a027c04d0042006403a830f136a02dc17b829305363dfc1038777073a0c7c0368c56809b013402780b7052602dc06f824b0ef9037e0018027033e04140af8fcc809f013c05140d9932a0a92027c027009a12b40fb80030a12127c256824320423cbc29d804e814f137c05f866e8147008400c807503c502861a68e2c809b03fc149829b009a) (q (ReplayFast.packedGroup 6 0x2db40b18649051a2d6403c899911c50216065803107c201445d683c9173e15dc5b6847108e629d406e8afd005e131c0e680850322186431086a3124a2e24399826b0b3a2d6414c869c810b00bc0e6848c80a30144120832f161101462648a81038e00c406583e1170a0f245bc857708e211d421785d504ae2bda018c241088a0bb41f98051006202141978b76810b021401d81630c921ed4146807901922da459b828101ae3d3c2648b1e81af02f423a84730dba1aa4358860b04b206d42b88763078103260b186490f6a0a3403c80cb08ea11cc2628f3d0dbe1ccc03f80c901720f042528571093a16742ea8511036a2a0457940c99e7a1b7c39986e30d0a131401d84110c9a0594238847508ce11cc23b838901ae03cc07a8129024e04ac21785d50b3a168411885750ae6186c30e81030d5627e40648a3480ff3cf436e86b1017a01fa042c1630c921ed4146807915962b9c5648ac5098a0a040428a1f158502162bc847508e61b7436f86a90d621ccc30583050b3a06d405c85d50d260f02018c051088a0bb41f982410062021419a8a62810b043c3da8085017a0cd453640858312021433f86dd01aa3cf407b8a92831329b45b480f707110216358808500ff15e403f8b8c810b0cd4549407f898a3cf41c486df05324212028c1630c92111417683f30f6a0a34120830708e611dc5b68ad1175a2d640c480bd0af20c0c0df8a7500a203dc56780d5054e19fc34186650e7a01fc3a38ba906ca2e6404080851552253c59e41bf817a2db41208079164e137c0298281060a1acc37981bf03390c0e568803915f900c6181803b0062298a181cad1005a29d217dc43704da176a121c43701a602fc12142ed81960bae2f78962848323fc58088ff172e132454080cb11fe2dc4222816308ea192423981b5037207345948a79165601e402c828d1efa28ba11fc28111c5032e06582ed048213f417585090eb608bc4b740cb81960594326823108e211d418c823f16210bb647f847108ea0bb418c82c385862ee2139c2731621090606581650c9a08c40aa8f630c92058c147847108ea0bb417d824108e211dc5e986390736093415d42fb82ca058c238847502aa057417bc31911450bb63248f3284e70fa41398ba085d32ee407d8ad48197032c0ec82e88197032c3248f331f2109be0b2816302aa057413742e785ce2a1c19a8ba08197133406542e991fe064c16182e885d719246e942e992d62ecc1a88a6885cf0cfc1988a748197111424e84cf01950b4e22286451f810b46549861d151d0b3e23a84770b1a268a166c8ff066a2c02165c34f067a0d5439442c98252248a12acbd306a60ce412a42c788662f0a12ac255150d0b16123823511a50b0e1618a87066e29fa161c33f06762f4a160c3630017002c48542a9898e24ca129c25315c60f7c5f6833717b1094e32284450c6611d4239847705520f7c1e28ae70c3a094c4598a4884a72b6c219825315ad0aa632284450c660aa423984770c3a0b0456e83d3058622cc128825386d6094a161c47108ea11dc527895514650b0623884750582293c2108970858311c423b8413056b0c7c51f42918aee15e41488b0c85532fbc19b8bda85432bd42ce429b88ea11cc5b38ae917c10a5e326847108ee0dd4584856715e10a4e067803903221a8c39982930f6a0f145518b2115690a4e222847108ea0fbc8468ab085231ed4579428b837a2a0213fc47108ee2bc45574277897600ec7a7425587fa2ee211fc23f042209548068bec84e71cc4152426f950e2b7407b88a284cf0d34025425b87aa2b0a12bc4c51f46287a12acab5041e2c42129c25504a60f3451e875f1635094e521821d04a5095655d8a99156208142198a5284a72c142198b0c84a32f1c2198bdc848704ac5c740cb87ea032c1f5423f969207e4588423d897212f458f42378aee15e45cf82338f6a2d6205bc6470aa6153c0ca85f4803f02dc00f828c845f14c429a813e844700fc7cd416d8cb614242d3816c84130bbc2c44207827601f20f9cf5720a9039605f83b68147028c072406380c62b02049c0930a5207ca101c39309e108066348ecb068e3c020c5c93d0649048e273818b0245079e293813e838713a44474003800625e20e0c003132506ee00185ae834b000c7f9419b8006246a0cac0030b65063e001860c831b000c476417b800624020bcc00311010456001811482ef000c3bf4175800617220b9c00311a103be00180ee82e3000c7bb416f80062daa0b6c0031f1d052e00187368293000c7b441458006181a073c00301cd00ae001802a827f000c25a412f909a2802096c12d03f23282096cd7503fa3222083c1071921048e0018f350a4e16ca08cc227124d0446107821119a5041e107821119f9020e0b88082820705c433d40ff899a1382076c4bd11c90396598800881bf022c46040a580661d02041c657054101de20d8dae80df0a7c1e7406b8cae03b2034cb3315d500a60b585d8804b0a4c368401781be005c004823704721e1a00bc0a3002d007e0a782fe802f00a400b801f00de0294041401f82321dd200bc029002e007c03b818f004a06340358069013e16c410087cd01321e02034c18f031a01a400b801f00ee01ac3c08239001101ae004818d0592079c6154029802e007c03b80091ee201ac0c7818d0f3a00a41d380e500d2) (ReplayFast.packedGroup 6 0x1ed413c402d8bc600c423d802d006e03ec137804b07fa25cc17440378062012c222803716da12ec01e83f503a20a2c57b403d88e211d421780310c92043201bc03108e211d432480d7006205940b1847108ea05540ae86490bee0bda016c031006e11ec016847108e616f406e8924806f00c401681d1009600dc0de84bd16a6416435280b90d06161417d8242805b00c40258037097a1114016803d039e02c4067868107e62a0411940b1806211ec018804b006e00f40e7802d0c9217cc25e847108e62a045d685dd01ba24a44ba844912f500f60168031009600dc25e8b6d170a00f450f86e30d4e072c83d402d805a0ff405d803101e611ec01683fd009600dc25e81cf01da1a0482c86a50d4602fc341873301a604a405882930bba0dd42d0861d053503ce01886490be6012c238847507be032e18c8254805b00c432485f3005a11c423a842f0195035e1ee8afe819700c423884750c9217dc064c319150d02ee5b8803100960ce45bb40b1978200c4025833917b500de058803100962bdc57e80bb163e0a5c1488a99006e04a4544893f0e7902ee018847108ea19241ee85f706322c42058c031009600b453383fd06662c02016c031005a11ec238808508ea10bc018802d009611ec058823d010a11c423a84730de20c644ba897b16222fbc223874f150902c60428031009611c423a81d107c2071418c8272810b00c432490830be500b60188649019e0214058802d14ee17ca016c0cf010a02c43da815502c600b4018804b02ca11c423a815d085e0c645b188a3017a03541a6868317421cf41e88bef0af22a22058c03108e211d4324805104ce2e7c1ee85f706322f72042c067019e00c402583ad00a207440e28085086602c42db8031009611c423a842f0c7e0c641a08bb8816300c423884750c92099c5cc83dd0bee0c641284085806207440c9847303c224c2028c031088a11c423a86490be610bc1f74031888a11c40aa815d08e611dc065803107ba0f7c058808506ea0da40a180d700a2032449282d315e22f0c55784330591014606b844502ba032c01883df02aa02141ba814306d202c402888ff14f229ec52f80bb14fd035e065803107be02141b480b115ae03cc56c40c9888a0574065803107be0554042837502860da405888ff01ee2dc45b98aa516ee02ee0948966810b0144065803107be021406480bb151d032605880cb00620f7c04280c901ea043c06b8ad7079a0dac563820b1529043e018805114f60f341b58a6b0416297a06bc0f716e60f341b58b3904162a92064c08500a2032c01883df07ba0b4405d861d170a03dc57340bb95c603dc5c04085819600c41ee8645088a18cc058815507be0f14238815d08e611dc492814306d602ec042861d148624345ec40bb806211140ae80cb07be05542388473124a050c1b580b108ee25a44be897707320b1a058c0cb00620f7c02883c507ba23fc222864508ea11dc5da8adb16f22a0c07b80bb016218cc4b4831f12e102c6065803107be0f1456d8b7900a22a0c07b8155088a05741ba814315622f3c09480b1110d02ee065803107be0f1456d8b7900a22a0c07b83dd17ca0554222847102ba11cc30c861d124a419c5f04051819600c41e280d7161a035c02880bb01ea032206bc0cb00620c6c4a183c507be0f7447f80d716e22f0456a8bb5165200e402881b90919035e018831b1286035c093812b00a2043c05d412b807219240b1828f019600c41e283dd16f22f945968be1098e06e430e819104361a7c35286a3171e1aa434187330c16167c2d082a9040a15c414c8b5f168a10dc15780b904d1049e06b8039019600c418d8943078a0f7c1ee844508e205540ae84770a560dd41b480bb02862de45f28b2d15622f145e784c7037204a404083830322266c35283a70cf2026a06bc0cb00620f141ef83dd15b6035c129410f81ea032c01883dd0c8a11142958633021e2f341b5821d157d043e05f847108ee15dc17187470e721bfc48583b708920ad207ac0cb00620f7432284450a5618cc1ef88ff08ea11cc23b84331472292418f8bc115aa15dc15587050e8d0326065803107ba191422280bb0a5618cc02880cb00620f7c47f844502aa05745808b0506d6050c12d82ce8177014401880c906d202ec582805101762c24079c43308e211cc23b890c81af014405d803101960f7c56140bb80620da41ba80cb07be0f7447f80bb15aa2b9c54a8ad915ae131c1c1843301021c4c376835e817711140ae80cb00620f7c0aa837502860da41ee88ff017604a41718bc1179a259c5ed40bb957e2ab42bb84c701760aaa064c051019600c41ef83dd17f22b8c2bb8b1b098e0b8c38981290e722aec37f836b05562f2a028c03100a2032430e80d706ea2c6a06bc0c90c3a0144065803107be23fc222815502ba050c06b8b051602096c4b38b0881af00c41b48b1a81930144065803107ba2c7a028c051019600c41ef837506d602142bb861d15c62e045e580bf00720aac383870314290216018836b01960f74238847308ee2f6c5e6843312190146065803107ba11c423a8649085e01ec4d5820f04fd00c606584710062021423a842f0baa0f840288bad07922e7c2bb8241088a1914239847715fa131c2ce87390d62032413586371712188410c821b15522ea41b78b9d173210cc1c18a388193))) (q (ReplayFast.packedGroup 6 0x34247825314c20fe437a8675033a2a6c01d821f044235dc12880c083e7373419b8dd8801b137c0298081086615dc00685170a3607cc6e78d7707060d7c37a8675033a2a6c01d821f0e3603020f9c5770bbe0fe40f983b30e0e1bfc33a87391536166c10f83370c4235d46c2871b1b4107de1f483df175604866e28de3066e375a08ec241078a0474685820f18ee0dd41088d5e823b2eac03d81b503b209041ee83d7078a095413782590146010c1338d0f1a0a33fc6898d070706061c26f8433039a34441ba82b718da02cc04088fd0486047421e8fb711ce1ab40d2812103ee3cdc54d426780f6076412083dd07ae095413782590086099c1ba82b7041e08340fc8c7318de2edc047426786fe0844106875d00fa2b846a281350276096e06a80748017002c1af425986d60da412bc55d1a22085c6364255848201ec0ec8bab1a92345c68484df04aa354c1b4825a84ab0f146aa83dd1ab6061c1eb8d57039a09546ac42418482099a12ac37504d9094e219848f0922298479183b28483090412a8253066e095a12ac37504a6083c19b8c788483095403d8bab008609646a883e3175635246a6826f090e0902139c0070ad5096603d8bab1a9209bc6a682550b2a177c1f7851508aa402212ac0a300f62eac1e882551a9a35246a88d0504de177c80e827909fe1644117825884ab09cc686825506ea095a139c27306ea09dc19b825a84e709cc13bc3371a1109ce107833718e909be284810b15e1099e684826704db083c63a42679a120dd412dc2111ab109661088d4e84af08446b04255841e31e2129c3371a190946291871a84870e0c338835f066e10cc68683c51a1508f637486e70d4e19b411e424180ea0c6402b8408847b0edc11bc0050321012e0ca804a84673cb402a80748447133c1e2842f0ee202e40c6421b8a921b84507857c843340742be83a905760c844ac40b98a8e02e2104c4c7091a1c4c00280350e7233a437f836b121610cc77742059f9a07bc096837517ed079e30a829c83c333e419b8ce083a30e9c2b1404d85e2013404240a7860e029a0e7c5770555073625f8519061210cc2bb8725092e1bbc33682c0814f15dc25f80810066146405341c79b92371c19b8db6825331fc6ca81291a0507162a58f8c83870c7c7e286eb06ad06fe141839d074e27020c4c5b7031106f6089826d0311007e12e82d5003d0186030805d00fd06e62a586af072635aa0b7c5ad038101e6273807902de04fc2e88084831317342f9414b8996052c3c1416b85de044c07a80ed03cd059e0b3816b01fa03e4681416b982e03ec60741678d963082016c02d0411018e016806282cb00b41114123805a048a0b1c02d0385009e016802682bb00b44c140c7805a031a0aac02d1205052601688aa825700b44464127805a1622087c02d0b01043601688c881eb00b446f40f3805a2c92076c02d0b150396016901e81af00b47ee40d5805a3caa069c02d0ea5032e0168f80819300b40a440c5805a3cd205dc02d1eb902c601680c4810b00b4328407f805a059a028c02d099a15ac446404b82ea17d201dcd87050235a201bc3931fc500c60168063065100be157825d12b900b601889a1007600dc018802f005a0cb423b8bab065e0d0c1ed8bb8807700c401d8037005e11dc23d8bab065e2b5201dc031006e00bc23a847308ee0cbc1a2834315ca2ee402582eb16e22f042628f3d00fe1b7c5ad873315d22ed42bb8920806f0214018804b08ee11d40178ae5066612ec028847b007600dc033802d065a0f641e1827717822ed436e86e30dbe15dc05f86ff0d0a1ccc544838901ca3cec05d859c810b014401b8475006200b4196847115b20bac01d8bdb098a0f0c5e78577019210ba028c051006f2f4c018833101a60b2c0254031805a0cb401b83710c9a15ac4898037019600c45ed8bd917a612fc0588085179d032e01b802d07ae0cb2058c031006e2f6c2bb802d065a0dcc557802f07fa2ecc1fc83e515b202fc01980d5076d021601683cb0659014601683db065900de01b8aa9041e2bf201bc0371752084457e40318b6e11d4238831900a100be042802f08e211d432480b1005a0cb41eb802f14ea03cc54984c7019600b4196847108ea10bc1e185d5150615dc2ce873f0d4e071c152402f81e6032c016832d08e211d4324802f039a03d406b83d7078610bc2ea85f311fe00c4263905d046e15dc19a8bb481af035c07640f581ae00b419683d901d903ce0798a6701ae2c42079ca67005a0cb41eb8afd01e60b3402540f3869a2bf2076c0ed04aa012a076c8ff0585035605f85770e0e1bfc34287390542035206bc355067e0d4402580d391fe2eca065c16502c611c423a815502ba192453880cb11460c6419f85f711fe2dc2065c02d065a0f64016832d08e211d432480cb085e0f5c2f98b6d11fe0cd45b840cb82ca058c238847502aa057432485f505ed03262ea8948816317d40644085810a012c016832d07b20f8c0584085805a0cb406583d907c6021402840cb805a0cb41ec834d06922a1a05dc16b083902e6298856a816323fc1738bb9010a012c47f8a7906962e5a042c34914610146016832d07b20f8c5d0403d912a224c20a8898806f00b41bb832c80632a4c5d68335178100b6016808508e211d4217802d010a00c4025847108ea032a016c02d00a2) (q (ReplayFast.packedGroup 6 0x133c040c0530aca020413c827d04c603b4172815b02a6050a04dc0a306d20dc4267804305de0c0404d85650a12014c0168075021e088c1f7409b85de3ed43c184990a76142c2558f63018a031c2fa814d00ea0fbc2e58441003a0f02040c5b70b5a014c24c850a80a713fc11740518812101c0b086410c8e17a4028403b8146039c147800f0c8e15aa01cc3d1019a09e2007c00f00ae01d201ac043078a10bc3b8807480670c8425b8938801f041414784e30a15002e00581b500f500368058b868017002c1b5836911b1002e0058d8f0242207a005c00f001a243c0028bab001600cc6c68e6f00761a943418679042239c41ba8cb301660292019c03306ea00d46b182111be900d60198375030e137c01c869f00760cdc01a403b898e2d4a01cc4df030e1bfc19b803500720f147a1403984223a040e78e8a806b365c6ca8d93039a0f146c8403387060c1c06780351ac631fc094818700a6137c01980810166026c33b86670dca1994191835f017e02f41fb84311b222ba46bf4035898e00e40c8869f041e1bfc65d833719720f140e78cb68017362c005820f06ea32c2007c00d121e00145d5837107960dcc1eb800f006a362c658821d1ccd00d608e8383014e00ec01a40a79b2e3a047438df5098e15dc1fc805309be08f4191403b87060d8437a86a7098600ea007cdf11cd632d472e8e7b014e39ca006c90f001a0dac1b38369030a0f44083400d800a2eac006819d1cfa0f741e88df11cba363c7358e771cea39cc0c38053060e00e421983f9017e0ed4383800f010232d41ba881e833b0f8c73e41859b323a3410e8cbe823b0cdc736400d9756003408e83dd030a362c1078cb0830b00d4107803a823b36641078cbe801b2eac1ba800b001a0f746cc82111d19002e0058d8a801b0cdc74382111b2500165d58005001a04740c283df07d23a2419b8e68830b34ac69c83dd066e34ca08ecd2f07d239f2006c00500f607645d5800d023a39ac6978df11cba363c1f283d3030e137c73b8e73039a39ec090c375041e32d208ec36b06d219f2006c00517560034090811d07ca0d9c696411d9a6a398c1ef811c824304846968d0306d60da42ae412187be0f4c0908337088a071c72d4121888a071c736400d800a2eac0068d8b1a060f7c01dc3371b2500360028bab041e003401d83df07ca398c08ec3371d0500ee63883731a6900360028bab001a00ec08e83d31cbe0cdc73f411d9a660cdc695403b87be0f14698400d80f6083c0c2800503b22eac00683df1a2a34ac63884df06ea073469b400d80f6083c00281d9175600341ba8cb1006b0cdc65c400d830a002c19b8df304423a1a005c2111ccd001603d81b5175604741ef83e507d20f4c00680350016001401d84c7042204840ce85770866078477385df04121ce439f86ff0d4e08dc1dc41e188660d6c1bf81d907060cdc13781e1087a10ec7db81590c8618441188b610bfd078651b8961053e2874180890c833b3c1c19b8ee482433ba419b8f0880772eac1088eed066e3c2a002c00b001a04741f481210016003408e83d307ca0f7c03d81b5175600ec263819d0322001410884c703ee3bec2ef83f90aee3d5c1db419d898e1a8c399821103ee3bec2ef8a448077084476e400b806a003408e83d307d20f941ef807b03b206d45d58375001600ec0ce820f19ad0676263820f19d2339c67585df07f215dc219819c8077083c678400b8016083c0f0400b841e00ec2ef8cdb19ea33cc1c1843303ce1bd4383800a83cf325433a86b7153608fc10f83bd19560834128896c807700ec66c833719e500ee26385770b3a1ce439f86ff0d4e0644002890b086633d419b8cdc806b003408e83d307ca0f7c03d81b5175600ec26381f303ce071c7698ed10bbe15dc2ce873f0d4e064401a821119aa0dd476a42098b3a16842bb8ee30c3a3b920f9c00d023a0f4c1f281c703e507de7808ef91dfa187410441f383e6084477841f386ea083c67141e7801a04741e983e507be08440e381e706ea0cdc1078ce483cf0cdc77a41c786d60da4083c92703ce3de201dc11d07d22eac01d81071dad00ee08e83e907be00ec77b810786d60da4083403b801a04741f48337007604861088f0280770da4779400d823a0fa41ef8bab02422eac08e83df07ca00ec5d5811d07be00340e381f3190a36dc1b48bf083e704741ef83d303e62eac08e83df001a071c0fb8dc906d233da0fbc577175604741ef800d038e177c1fc833703ee09046448dd50416291c6ba8739053a1bfc5484241990e085c6e541f786d2371a0e3c36b038d003608e83d307d20f941ef807b03b22eac006812100760dd40fb8dbd1b8636e46dd85df0abe146425f861d0aee291c151852e83ef0dd40f981f71bc235a40c3822189be07320fbc5770866177c1fc83b30dfe1ce452383370e5d003608e83df175600346458c85066e3222006c11d03ee0f4c1f283df00f607645d5800d204e08846de8dc31b76177c28c8577148e1bb453042218442085c6ed42218aee08846f08d690a3212fc24142218aee10cc2ef83f904a606767ab83b2801b04740fb83d307ca0f7c03d81d9036a2eac006803b9ba2377419b8dbe801b00346de8dbb0aee177c01d87010dfe1bbc39c8a61091e167201dc64b1b06084c1358d9c801b07cc0068d67066e35a2006c05309be) (ReplayFast.packedGroup 6 0x15340538523041e083400b80e5114e3cb47f78c9303d205640a881b705fe03a4265806101ae04fc27184e51eb60d9404f88b5049626ea074c0bf1f560012072c005017e029c072820d041e331c2a682f5002e01e46008347067633046618369040501e6265852303b201e481281f481cb02fc106820f1996029c2918cc7068a0ce46608cc306d206e427840d1818a14ea066c01701a1031617a822709ce033205fc20d000a02fc1ba80c501b21be4065c1db0195038e74b8c45066a3a3a06cc017019e03464ad82310a72001c0b885a30c69033e0558598818b029c291800505ea005c11380c50996139c29d80cd8a1605d406440c5817e161c1ba820d0df102fe107820d000a02fc7f780c501960334660800b03b50336106820f192606dc0028fef043e076c5d58cc301b22a6a065c70d12a62dfa062c005017e3fbc0538523041e083466580c51982134c29d8cc715e23dc47dc8b7f02a20ce40ef82310ea2330a062c20d041e332c1a28cc6817f029c291820f041a001417a8017044e02fc66584cb0296139c28580c702ea048c2fa40bf841e083400280bf19820da4663839309e20ce466140bf897a072c540403786de00da053c20d03f203441ba8e13000a3dcc075834516860d1c1978c2b1756385204dcfb509d606ec31a408d821e04fa02bc1fb042a35f2027c0e303f6084c63e40459b420d4c60c403b868a0ce46cd8d9d0073010c7eb40359d46003e1a883471d5a3a541ef80471a8a01f41ee83c5024a3ac475484c70615001604d8045000a00e40f181db0076003c5c88c191b420d1c19d8d9b006a367201dc00f0422083c6668c4b001e3a8c1a3833b1d2a3a6c01ac04700ca015a007c4e7002e402c29184cb003602440f8813f1e2a183c15c4005813602340459007007e013c5328f490072032c0ee8a5d09363eb4806858f000a024c02280351b4200ec0b480af0b3215f414c800f074e283a046c005013602fc5c8404f800a026c78c8f3f2016401c5c840058072026c04980450422083c0538a65018a40347d6808b0b1e07bc8038117009e032c0ee82111d4602341c78e9b000a0cbc74a408d84c20232065c03f00b2015a062c045013608441078ccd017f3cfc80540a79e323cfc80590071999027e6628cc30706331a02bca5d0116128c02b81ee8137026c0228d6f03fa32040ff8da906ea366c053809f1831029e04d80451ade07f464081ff014e36a205ccf3f200d029e1ba8d9b1b4223ac1978d9c813701140fc80d1042238741ba8e13013630ac04fc34701d5026e108804503f2387406883751c2603ac475832f1c29011610681fb042a084c0228d7d18fa027c04d40a5919605b204fc09f06ea35c46ba8347065e0d0c60a8d731aee10a4479409b813607ec106804515da084c63e82151afa005c00380a5014e014c076810f04e9029e26583750a1635c42728d73065e35d2052c1fb041a01141098c7d042a35f404fcd7b1aea0dd41a28d708137084c0fd820d008a31f410a8d7d1aea0dd46b8834700f63052033c1950ab1014606581b2808b0114805803900a2026c2848066813700e402880450a4607c48058091000e0184033cf3f03c5018600b84ff0996035c09f4045808a00e202bc017005606cc08d8265009d01164a58fad011607bc02b8215041a2c6401a82f9002e026c0228067200e00fc08b804f1e9226cc04f8137015e344407d8de100c20164217846f0afa08e41d389eb205a273a04fc1ef022e005c06a806184c200aa022c09b1296022c0f78a5d094608541068b19006a005c0ed8c25013e02bc07b8d111fda0114099804f00c20294086409f9296022c10a820d1632053c0a880d31a2203dc057409b9296022c0f78a5d09463c6417f807d200e053400881db009e09740d940578b1e014617e8a6480730bf40a34035806a08340fd8215042635b46cb900d18fd00d66c481f90422083c7038e51201a32ba007c0551361002e03d80050a12243c26780431e7e01d4005809f1e5e00740518a65034a1e6c2e98170801701ec002826f013619f2002c035008600147a48f3f013d001600780050146010c1118074800b00d41b98005019e002c1f7809b121e133c0218f3f00ea027c01d827d00aa015c37e80e50071002e01a8373090e026c5d5804307a2014418c85ff00fa00d404d8373090e010c5d583d100a2029c18c85ff0116002c48784cf00763cbc2be83a70435029e01a837301362eac05383dd07a2121c02883191e0208446e740a7806a026c5fb808b20c20014067804304fa1bf40534035921e003c02182330069029613281ed005500d604d800f1e7e02e42a0400f814a00d4267809b0016243c021800f043219f2052c035099e116c04d800b121e010c28584a90946003c2cc8219003a2fdc0d28a5c806b133c28584e30952026c5d580430602029478c8f3f013e00d2052c2ef099e142c05280f2814f022412d403580863cfc074803519ed029604d8f631e7e1bf446089268137026c29b80a51142029c17782fd017b18b407940a7813614dc0528043099e243c005800f006715f41278032814b026c29980a306e20dd403d890f099e010c1378501032a05d40cd814520963d641e28f3f00ea164c02a812d055e081204dc37500f6133c04d84990a76142c291826f0259026e00280cf00f6026c051837106ea)))) (q (q (ReplayFast.packedGroup 6 0x2e4c79240cd802a2dfa03cc889049e24d2039c54d043e002417a8175010901a645c824f138d004e001806905c20b544cf80a912b6089c00d80131ef200542b6894709a601cc03c40cb8196320a034c0151f562dfa02ec6f71ae1010e64281fd1ae5005600a80cd0ec2078c7cc805d1ee601d42788599008601a205acecf03f203444df8bfa816702cc05a8bfb03f22ff2075c51f01b3183c09f401d80220072066c0cd0ade0052066c1e3000607740d0821f0012068c112816f01ad032e64283331919011609383f2806b011460980fb18d1009600c87f90066009401a80cc809f04f42428182806b0a1435e868d0196108c0278980804f058c1944015843e002417a8003006a009c0ee81e30602068c0d080e90b322d74493811901c6005479f80751182010404284ed01b23c9a00ace3700060b544938f7911b23cfc03a81f5002a010402184ab04d2095c1c0827907b233dc2f080fb06d900f6526824f120e00f2071caf10cf9036e3ae81d6804f00d40f180e301d6249c0ee81a3033e068408c8a5505ea000c79f807511820054020802701b609e40fa84ab04d103ae0f181dd03421662074c0ad044a039e5788bf681cb1bf406a859881c700d407181dd11b2067c01940e383c6001c58e803f181a05e2027c2850d721d0c29280cb1762013c7af40d3833e064c06940cb8cd2093406540e18222386a06dc21f00120abc0f5819504f103662948f79032a2eda050cf7309e206ba01dc8c50422028201ac1e303ba068458581dd0342068c10f8009006a078c001803b1ee613c42cc8069825a01a40fc820f194a0d1464e406980d2034201dc21f0012089401d80d79e7e01d44cf8041176d034e3fc80190066034a04fcf7309e223140fc809e81a7109401280cd0e9a0a1407088f70d7a1a3444d408f811e08b2058cf73005f2bc4096402b844a087c00482f503d20b6c017802b030602c413c40d19af607f464640cf852a322c0fe8d76819b235c1278a0c8197093c47a402580060afc125824d004902fe1588091133d029e7a0842e814331ac4e28c550666317204fc8c7013e0284617409f86660cd4619409d82ea17ca03cc6af00f1018669b8c4101f23a1a02bc8a911d2244448c806b119d00d62aa80348033006412685f0808b03f407b8d60803322441278958802f15f414f82990472273a007c193035a03b4143815d027d00160d8811501ce01fa001c0190006015c0458005013a005c0078fef200e3d2457880cf1e59007600e8178801f006400b803f1286000c0028019013a003c02282151b4e0d1419c8060808b379c1a283391b6a027c6e14017813a005c02280051fde2bc47b881db16fd0276001800f1b4208546ea4017802e0116001856f0032003c002809d042a30646d083470676366c0228d9c813b15bc6128dd5068e0cec6da8dc3008b0dac05340178006001400c800f002e011410a8c191b420d1c19d80619b36027c6ce404589ce30946ea834706760d447b68dc31bc2142c01cc4291fd1005e001800f002e08540228da6802f30946ea83531bcd000e00c80050006036400280031fde00641ba800f002e00e42a687611e5a017c4a98523129e05640a88061175e0ddc245809b837e09141238549073223ba01cc0170996000c00c8375001e00144f48039045a3ed407f86348073132c7f78375128e03340a880ab1f723dec5788bae802f00641ba800f017d000e00180590b320062001c09b007200142a682f509ce005c117810f01da00641bb8b1d0996032c001809d02a2017406d802a81970064002854d163a3fb413d40398136139c265801906ea003c00282f50072052c28580c713d102fe5eb80bf18360d4c6d940bf868a0d1c611409b80320dd4002836f072601e62788ab880af003c02b81008007153400b8f990006253c08b80d6809f158405a88f68073005c04b80070a3a026a01ac647012e001c28e8fb5037617ca00cc0390032084c0078b91000a322403c8c8301822fec01a833b017e321201ac00f0032084c002803900f2320c0608b91009e005c01a80ca8183002c4878fee80f3003c00c8213191201e41a38bfa80f3003c00c8213191200e45c8804f000a0bd400b80d10a9a01e406040d1802e00d4060cfef17560cbc642403b85ea00ea01cc00f0032084c6468c89068a0ce41a98c83190a00e45fd403b821e070200cc00f172200ec265800500323fbc0278523002e36840698c19068e0d4419d80d11b3603046ce853b06e213940a283dd0c6d034e5d5800b1b3a0cbc6cd403b801e369c6d0803b00890066007804f1722001417a8017044e006401a8079183203460078b91000a36841a3833b1b36367405fc369014f0e4c02f40358996148c0684019801e369c0078da1008a0d1402c8b0b1b35003e0538211041a07e400c8e1d041e333400280351fde37f40db80bf1d2a002c751800f189502fe7f780bf18960d1c75140bf97563a6c1978ea2806b02fc6259041006902fe01f8942814f083400c8211041e33347578ea306720d4c74d88eb1895027e1b58202804b009446e4019841a001417a8017014e148c05f854d013e253c07484cb01a63cb47f7837502b2054406b8061027e05942728377091600640db81bf01c5034e265808b129e153429182f5002e0894273813f021e03b406b815701a609ea04fc005017e) (q (ReplayFast.packedGroup 6 0x140401e81210146006407e80fb1e4a095c79f8041009601d42a8801c808f0014012803d05ea0484001808903b601541808047020203e4073404780aa3cbc0238003007a0bd404480ca808f0014012803d008e0dac03e839304de2fda02ac03d0006001401282f50112076c0d08121003201a408085ed01f23dec06d83df1f7a0152034c003000a009401e82f50112141c28080a3006a0d7458e85510095015e17a8231045a031c05488c080670bd4030822c804b00941808057124e001c01e8121000a000c46c8033033e076c1188f3f02be245c54b828880af00941808121000600f417a808901a6076a02acaf101c9009601e8121000a015c02a8057124e000c0128121007a38dc16a8f79000a076c2738f25122e142c0fa849d099a133c011826901c20e0413c834b07b633da02bc025000e00f409080050006015c0ec803f045a245c76d405783b6000c01282d5000e00f40908005122e03a45458f2880ab076402b402580aa048401e802500af3fbc0714055807a0bd40908003004a02240ed40258326067c012403d82422994180812114ca0bbc0018055007a3d8c79f81510112249c07180d1012607241cb84ed010900f6002805503b2048404f88d9025e29940018079053201a423782df007a015a04fc12100aa02e4001405582422994797807900aa3c9446c80fd00ad01560908a6500aa01e400285010006076c033803501d6036a033c35d04d6006c08981b280ab01540908a65000601e479288d901fa016e16f805794ca000c16a82e100ce085c04f8a6500060afc16f82d500ce028429680570472040c084899080ab04840978055000601e402d80f501b60a6413580a700d1016e532800305aa416a02ac12100f2000c01a835d0116002407a80fd0bfd0116087804480171664052805b00aa0e54005412980363d047df41258a0a13fc320817701760b92090c0050a1209ca05ecb7f05de02f4495411d9f5a2fda08dc62d0e1a021205ec0bd1e19025e04b8f8c823313f402680c905c9045e70080da822b03b413c410393f6280c081899082230054792410d975e07e45c54107821e049c1f841058996228424c862d025503ae83080ea8203037c04586cd018d03e617a8f730aae018606f80c6806b059c108803500c103ae06f8fad018d036e00480f501ee036a06cc5070bda140406480c705ca183c309819a81770bc404280bb01b103965ca8211175d0356075893c819727a41088201019631541a18c6681970d2c1a88ec2802b038419a801501c20cd4344821119bd018e021805d065e04b2002c063000a01ea052c0951e7e02241ae8140800b001405280070ad9022601f80891e7e0392052c0a3014901660b4841f016901467d08dce8003417c02881f903fa0002028caed041e2a7a002c0f900c6001453282ef019624747ba81dd00b20142065c0f9000a29941808f2f00c6035420881dd00b204041ee800514ca000c17082d50312019c83980ca820313bc2f985cd036503e600280631e7e035407c8a650006249c16a81ee81a3149c06840d580c600fc002800314ca022479f859905de1bf406a40f9800a000c53282e1000a04bc532852b000601e418082df05aa109403340b994ca0b7c05c4043808607e41078c9e81eb03d470881f91b2d03d61088da4813b00fc0448164802f02bc00b816880c7018c2b7809d09a203d403180a30b4a05ea04ec0f500c6028c29a8531013903d6003856d00c5017602e81f9041e3272068c2b303e1030e0e883a7121a0e6422380c311dd033615e82e4816b26cc12585b481430284474823913b90286127823b118501a64248068813f2f7c127823b11a501e6539824f0476222a031c00500c501a646e823913a5019e00182bf00ce015c11c89fb1406264404189dc80cf000c15f824f0476227c46988c301062332031c1e3170500561078bf0801307541088c58800b005403d800900060b8400280cc80130024002c0050ec2019c7b984f1013e0dd405a820f03fa034402183411829002600280cd00c6019c1168009000d019e00280a080c703340028957007723e4794402992fe091412388f48013087c0048f6302a208ac79484eb0aa2019a013c0690492301a00fc079048e092444b401380360072002c01500f604040098003000a06f400385690006040400281bd03ca00544e482e105be272c4c38027048e092444b801f0602301a00fc0290e2a1b1c00f82ad11d1009e1808026800b001400980150076040400a80131f4a0bd40018b5d1e4a03e41aa8f1d19ee3fbc5df80e3030210ac03183268077001c2b489c916ba3c9427c84f700f201b445d402780f201a44e58003057e261c01487150d8e0b54156902b049e22c2002c1010006037c08280f5000e069c0028fef020e009a002c1050202000c06f80f5000e069c0458015043e002417a8225035200ec023807d040e001201dc003020203d40038013034e009c01d8fcf1fd20abc7a040f59ec61c7c07a41058202000c0828107808e0b7c03e4105820a000c08380ab1fde037c013c2f5004e2ae2083c1050006040416a8c98820b000c0808013002a0bd41128f1d020a011c01d410580fa081c16b8135151601fc2518c8e8197085c10880ca81f32d7407c8f2482030334009856e81ff0cac79340f981f20d044e18211190903e6107821716ba) (ReplayFast.packedGroup 6 0x35a006c2f50aca132c02f80ad1f9e03541e34001800a051c28481690016001c0518003015e1094008800d07be000400a801709fe159429b822f01da009c245817f029a0494066402789fe08bc2848565003710bc49e80dd0249005e049837a802b007c029400d828e0014284800b000e000c006801b05e6056c0a982f1002e00541b88143006900560cb803116e9003600a8147000a142400580070996028c0ec8f3f001a005c23788f300c60dc429b8080803700540a38005000e15940518003004e0dc400d80ed006605fc2458125029a0af401ac53705c900ce00280070aca02bc01381470a1205a4212801106e2006c255800b0996028c001842f127a06340928af901de052483981db028d009e0a38005015e14240b484250022001c2b280a30006006c011c045003f159422a8509085e118c092893c8037051c0028019000d00560a38005015e14240b48425002213fc00385650996028c2798003057e417c05f852320163f446b580d1012604fc00d802301761abc0878127127a16fc2e8806f002e03c403f804f07e60c5429b8015047201b44e789e10386278a00ac8f111de23ec32980768023001427f800b000e159426580a3019e148c8058fd1027e006c79f80bb0ba23efa005c007000a159405180030022002c58e835d003e005401a8036803f138c2738026802b000c00582f5003e005400f800b000a001c265800300663e547c884e3004f009c0aa4033800a007c003856500160dd417a801100060ddc26580a301f200cc2f6805f02020464086817f0135007e0018007000a002c27f8565163a0d7417a80a3045e0076076801c8033028c029400b800600140038011003e002c1778015000a000c0038011003e002c1b78377208e40342b280a306ea00e42728019006d00e600380050aca04341c781bf048e08d408f88cc806f0bbc2b284cb1f2a24542f680c702ba0324026818f022a185a005c377208e159428484ff001610bc01a835d04d604a201ac37706ea1594051805305de00b408783f2803f001c002814700061594005801f035a064c0ed4031868e29ba00fc005028e13fc003900d002215940018035006e007c018808706b900de00281470a120044003800306ee403401a848b085e02d42b2800b06ea13fc20884cb0a56028c086836f0a6e08bc1c780c3031e24f201ac4ff0aca028c0a6813b024a14dc11782e501da0af2018c37509fe14241bb85650996028c018848b085e100c200815d011a0fca018c4ff0aca028c0a8813b024a0dbc11786af0315009e06f8760802b00fc3b2803c802300440038375000a00541b7856500f60084272898d1ec6028c0a781510d5e0c94117802d081500460018007000a00542b284ff06ea00441bb80a304e20fac016822e803f00c41d88f7a802300140038565002a0dd427f82ef002100560018015000e00142b28147163a0bd401e83750042017c05680371ee500560018005000e00542b2800b06ea007c7b9805f0041007e0018005000e159400a8b1d06ba0bd427f84cb0146148c4cf813f055e00760878278802b000c00280070aca002c1ba8021002a00661ae801b010e3dea00ac0050a12001c1bb848700b218a41ba84ff0aca00460518107045d001e002801d000e000c00c8011007200d400f88d900f63c9407b825707be025c02b801509ce01941ac401d803a006401a8301004e001c00f842119ed00e600c80050a2600d67aa8010805307d445384e7116d007600882f5000e0064051800500062dfc01c854d008e13f403d89271e4a007467b80c711b2230429380f7116e05cc12b825f03320f7c2028110803b0064210810b0051004600380190012007403d8011124d009600182bf0c56009411c89af130a26a42268099074e197a012c8ad113a22c403588b8802300645c180050a06051c177800301a23c94038801119ee031c18081c5037e19f2008c01900e201b4210810b1171002602a8247046a222a003c00905ea001c0028019000600947b18011003e00ec1ae803d006a036c2f680df012e021201dc019000600140038009004a3d8c008801f02a20bd400d808b177a045c0d5826b022500d600c8003000a001c00480251ec6004400f82f506ba00f401a401182a2028c28184fd0a9a3e64796816b040e00442c1402580120bd400380050032000c5bf80390a9a01ec58e835d006a018406d40098032001c0028b8300f6051c17784fd0a0602540518003057e0c047b1817d1e6200942f680eb001203d40e981bf00aa047403680f7019222e444e8131117d009600c807b004a3eb408e800906a217fa003c007003a011c01d80050032011c00e80031eaa1434020401d8032001c00e4055925a08e444440478032001c2b58b7e80830b54545403d8dfa027201cc0390496091c4974039912209144444025803200762b58b8280330014012803d05ea04840018047124e006400e83011ec6038c0a885571fde031c1598f7900723c9a00ec121004a0064023801d085a038a00ec025000a00642f685ef008e249c2838501007a0bd40518003015a155c06380d901920acc4608527031e185c7bc809101da3c9c13c8405027201fa00cc047124e001401285070a0200f417a812100320c047b180e302a2155c7f781a1024617d42e385cb1f0e03fa00cc04719ee236400280250a0e))) (q (q (ReplayFast.packedGroup 5 0x340078f6302a2002479482e112ad00260028001000e003c00182ef020a076c7b18151060214040068013002a00240028001000e132c051800300220b8413580b70a76044c2909073072d0056000802e80270004002800700060bbc08280670022002620880088023000403c816703f230a400480fb01fa3042007c005000600040038a6505ea04140068f7303b613c40078011085a02c2008c007000600040028a6505ea04140ed800d1ee613c41ba826f0219003e003800f0086033c19b812c801f0dd4010400d8002001400384cb0146000c2918947001603140ed400b9fa20b6453240098002016c0014001801201ec00380050012000417785650a120c04005842f003203b4016810f0b9e1dc47fd82788017001400380011ec6053c18085090016003405180cf06320eec0294009801e00340008f6302a23e640be830100121044003852b00060afc16a82e1004a091c11a82c5119a227c04188c28013003c0068005000e00047b181511f32002426580a3002213f4298804a8023003400588bd084a033a007c00509fe1424006800105de001c2b284cb01460c047b1814f02a23e64007842f03b614c409f818d01da05241469072801f0034002800700023d8c0a8800b0aca076c09680cf06860cdc02e804306d21abc278400d8002003c7b180050006028c00381511e5a139c0a784cb0a4604fc00685230aca132c00a8f95118205ac45b400d800a3cb4273800106020bbc00580070aca028c284893b001a0524217831900a2105c1078cdb06763022007c0070006000416a8fd08003001c001800f0002002c002801100263dcc7cc812d00be054404d822900c5004e29180150c5a0acc06e82e48023000400580050a1200443b0812d03b2067c00e4011800a001c2b28001001e004c00180a3099613fc291813f05ea004400f83df001a403c09380bf0016005c0bf8125087e0a741bd40178a12006a009c0131ff5004600280a3000e000427f84cb0a4604fc00682f50aca043c001800f03b6068401083710092121c29b80dd00560b92007c001000e00142b284cb0146000c0078001000a0044060800b0a12005c3b0819f025a00765c380b30af9005e00280a3000e000427f84cb0a4604fc17a8565003900460008007000a159426580a300060044007c0171f321d840af80ab09ce3e442c1800f0331005e17a85650996148c00a82b3011e00a42738f910246003c13c401585ea132c03980f31f290046000800b000a00447b9805f00c5004600284ff00020bd400385650996028c0018523027e008c00280a3000e000427f84cb0a4604fc00682f50aca043c00180210026) (ReplayFast.packedGroup 2 0x3417a81d90112003c116822b0162255c0a88456801f000c0048005000e000479f84cb128e0b744cf400b800a00240008a6506020bbc00180070996002c0078f630112054400a82e112ae14ec3c180850a4213b41cb400f8002001453282ef00060414003400d85ea0412005c00b128d002600080070006)) (q (ReplayFast.packedGroup 1 0x240008005000e2dfc5c18f6302a21c347944003801200040018005000e02f45c182f50996028c291894702ea046a004c0050006001c00080090016) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23751 : (runProg 6 (evenMask 217) (s23751,get4 s23751 0) p23751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1081 22),Z5506,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2217,Z6720,Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R Z7380 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4724,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z6006,Z1343,Z1343⟩,⟨Z2478,(R Z6906 u82 82),Z2478,Z2478⟩,⟨Z3417,(R Z7676 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z588,(R Z4880 u72 72),Z588,Z588⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z6200 u82 82),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨Z2682,(R Z7038 u82 82),Z2682,Z2682⟩,⟨Z3701,(R Z7825 u104 104),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z794 79),(R Z5055 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1975 102),(R Z6488 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),(R Z7217 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4440,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1130 24),Z5729,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u36 Z2260 36),(R Z6759 u82 82),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3196,(R Z7446 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z300,(R Z4755 u72 72),Z300,Z300⟩,⟨Z1414,Z6044,Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R Z6939 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7715 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4913 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1772 36),Z6234,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2732 113),Z7077,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3764⟩,⟨⟨Z949,Z5179,Z949,Z949⟩,⟨Z2039,Z6552,Z2039,Z2039⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7241 u82 82) u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1191 24),Z5835,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2345,(R Z6827 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z7573 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4800 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1502 22),(R Z6102 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2547 49),Z6982,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3581,(R Z7751 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z717,(R Z4963 u76 76),Z717,Z717⟩,⟨(R u36 Z1828 36),Z6316,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2815 63),Z7123,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u24 Z977 24),Z5288,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2135,Z6600,Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R Z7262 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1267 90),Z5958,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6863 u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3272 63),(R Z7655 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4837 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),Z6162,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),Z7008,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3639,Z7782,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z752 79),(R Z5031 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),Z6430,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u24 Z2878 24),Z7165,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3883⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5456,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2178 106),Z6668,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3091,(R Z7285 u82 82),Z3091,Z3091⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1085 22),Z5595,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2237,Z6726,Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R Z7424 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4734 u72 72) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1388 u92 92),Z6014,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2502 u104 104),(R (R Z6910 u82 82) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3434,(R Z7681 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),(R Z4891 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6208 u82 82) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,(R (R Z7046 u82 82) u104 104),Z2691,Z2691⟩,⟨Z3716,Z7844,Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5089,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z6496,Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1171,Z5747,Z1171,Z1171⟩,⟨(R u106 Z2271 106),(R Z6781 u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3201,(R Z7454 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z340 79),(R Z4765 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,Z6064,Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7721,Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z4919 u76 76),Z689,Z689⟩,⟨(R Z1814 u100 100),Z6260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),Z7103,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨Z961,Z5210,Z961,Z961⟩,⟨(R u36 Z2049 36),Z6564,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u106 Z2997 106),(R Z7246 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4541,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5856,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2352,Z6836,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7633 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4807 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1509 22),Z6120,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2551 49),Z6987,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,Z7760,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z732 15),(R Z4987 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1832 36),Z6332,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2837 127),(R Z7138 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3863⟩,⟨⟨(R u24 Z982 24),Z5310,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u106 Z2166 106),Z6620,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3049 127),(R Z7267 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4688,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1287,Z5968,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6876,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,(R Z7659 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z551 79),(R Z4846 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7017 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3651,Z7792,Z3651,Z3651⟩⟩,⟨⟨Z758,(R Z5035 u76 76),Z758,Z758⟩,⟨(R u102 Z1956 102),Z6448,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7183 u82 82),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3902⟩,⟨⟨Z1063,Z5461,Z1063,Z1063⟩,⟨(R u106 Z2182 106),Z6680,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3099,(R Z7292 u82 82),Z3099,Z3099⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5629,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨(R u127 Z3164 127),(R Z7432 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4740 u72 72) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,Z6026,Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z6916 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z7693,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),(R Z4898 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6216 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u100 100),(R Z7051 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3733⟩,⟨⟨(R Z888 u26 26),Z5099,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2025 u104 104),Z6520,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4492,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1180 u88 88),Z5826,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6786 u104 104),Z2295,Z2295⟩,⟨Z3221,(R Z7472 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z366,(R Z4772 u72 72),Z366,Z366⟩,⟨Z1481,Z6080,Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z6973 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,Z7732,Z3553,Z3553⟩⟩,⟨⟨Z697,(R Z4932 u76 76),Z697,Z697⟩,⟨(R u36 Z1820 36),Z6280,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2782 102),(R Z7112 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3814⟩,⟨⟨Z967,Z5219,Z967,Z967⟩,⟨Z2096,(R Z6574 u104 104),Z2096,Z2096⟩,⟨(R u106 Z3003 106),(R Z7252 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4548,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1199 24),Z5860,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2381 106),Z6843,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7641 u92 92),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z460,(R Z4811 u72 72),Z460,Z460⟩,⟨Z1516,Z6132,Z1516,Z1516⟩,⟨(R u113 Z2572 113),Z6996,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3614,Z7770,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),(R Z5000 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1836 36),Z6342,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2847 127),Z7144,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3873⟩,⟨⟨Z986,Z5439,Z986,Z986⟩,⟨(R u106 Z2170 106),(R Z6634 u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4148⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4700,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u90 Z1333 90),(R Z5984 u92 92),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6889 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R Z7665 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z562 u76 76),(R Z4853 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7021 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3666,(R Z7801 u104 104),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z762 15),(R Z5046 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),(R Z6460 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2912,(R Z7192 u82 82),Z2912,Z2912⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z1071 u86 86),Z5486,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2186 106),Z6692,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3118 u128 128),(R (R Z7336 u92 92) u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1093 22),Z5651,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2250 36),(R Z6753 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3177,Z7439,Z3177,Z3177⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4749 u72 72) u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1404,(R Z6036 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z6934 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7701,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),(R Z4902 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6226 u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2706 49),Z7063,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨Z939,Z5167,Z939,Z939⟩,⟨(R u36 Z2035 36),Z6540,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2976,(R (R Z7237 u82 82) u92 92),Z2976,Z2976⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4504,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5831,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2318,(R Z6819 u92 92),Z2318,Z2318⟩,⟨(R Z3227 u128 128),Z7484,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z406,(R Z4780 u72 72),Z406,Z406⟩,⟨Z1496,Z6092,Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R Z6977 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z7738,Z3572,Z3572⟩⟩,⟨⟨Z709,(R Z4955 u76 76),Z709,Z709⟩,⟨(R u36 Z1824 36),(R Z6304 u92 92),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2796 102),(R Z7117 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3842⟩,⟨⟨Z972,Z5255,Z972,Z972⟩,⟨(R Z2108 u42 42),Z6584,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),(R (R Z7258 u82 82) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1259 u26 26),Z5869,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 Z2387 106),Z6851,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3268 63),(R Z7649 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4830 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1530,(R Z6144 u104 104),Z1530,Z1530⟩,⟨(R u49 Z2595 49),Z7003,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3619,(R Z7777 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R Z5009 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1843 36),Z6412,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2855,(R Z7156 u104 104),Z2855,Z2855⟩,Z3879⟩,⟨⟨Z1006,Z5446,Z1006,Z1006⟩,⟨(R u106 Z2174 106),(R Z6648 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3080,(R Z7278 u82 82),Z3080,Z3080⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4712,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5996,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3378,(R (R Z7670 u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z580,(R Z4857 u72 72),Z580,Z580⟩,⟨(R u24 Z1617 24),(R Z6190 u82 82),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u36 Z2667 36),Z7030,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3683,(R Z7818 u104 104),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z767 15),(R Z5051 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6472 u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),Z5499,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2191,Z6712,Z2191,Z2191⟩,⟨(R (R Z3123 u92 92) u128 128),Z7344,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1082 22),Z5507,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2223,Z6721,Z2223,Z2223⟩,⟨(R u63 Z3128 63),Z7383,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4728,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1364,Z6008,Z1364,Z1364⟩,⟨Z2479,(R Z6907 u82 82),Z2479,Z2479⟩,⟨Z3418,(R Z7678 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z590,(R Z4881 u72 72),Z590,Z590⟩,⟨Z1659,(R Z6202 u82 82),Z1659,Z1659⟩,⟨Z2684,(R (R Z7041 u82 82) u92 92),Z2684,Z2684⟩,⟨Z3703,(R Z7832 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5056 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1978,(R Z6490 u92 92),Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z7218 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,Z5739,Z1148,Z1148⟩,⟨Z2261,(R Z6761 u82 82),Z2261,Z2261⟩,⟨Z3198,Z7448,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z308 15),(R Z4757 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1415 u26 26),Z6052,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2530 113),Z6941,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7716 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),(R Z4916 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z6244,Z1791,Z1791⟩,⟨(R u113 Z2733 113),Z7078,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩,⟨⟨Z950,Z5182,Z950,Z950⟩,⟨Z2040,Z6556,Z2040,Z2040⟩,⟨Z2992,(R Z7243 u82 82),Z2992,Z2992⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4536,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1192 24),Z5853,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2347,Z6829,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7583,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4801 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z6104 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6983,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3582,(R Z7752 u104 104),Z3582,Z3582⟩⟩,⟨⟨Z719,(R Z4964 u76 76),Z719,Z719⟩,⟨(R u36 Z1829 36),(R Z6322 u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2821 63),Z7124,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3858⟩,⟨⟨Z978,Z5289,Z978,Z978⟩,⟨(R u106 Z2163 106),(R Z6604 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u63 Z3025 63),(R Z7263 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4680,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1268 90),Z5960,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6864 u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3274 63),(R Z7656 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4838 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1545 90),Z6164,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),(R Z7009 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3641,Z7783,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z753 79),(R Z5032 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),Z6432,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2880,(R (R Z7176 u82 82) u92 92),Z2880,Z2880⟩,Z3884⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5458,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2179 106),Z6670,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3092,(R Z7286 u82 82),Z3092,Z3092⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1086 22),Z5596,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2238,Z6728,Z2238,Z2238⟩,⟨(R u127 Z3154 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4736 u72 72) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1389 u92 92),Z6016,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6912 u82 82),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3436,(R Z7683 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z622 15),(R Z4892 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),(R Z7047 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3719,Z7848,Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5091,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,Z6500,Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1176 u88 88),Z5748,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2274,Z6782,Z2274,Z2274⟩,⟨Z3203,Z7456,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z343 79),(R Z4766 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,Z6068,Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6966,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4920 u76 76),Z690,Z690⟩,⟨(R Z1815 u100 100),Z6264,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,(R Z7109 u92 92),Z2753,Z2753⟩,Z3774⟩,⟨⟨Z964,Z5211,Z964,Z964⟩,⟨Z2050,Z6566,Z2050,Z2050⟩,⟨(R u90 Z2998 90),(R Z7247 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5857,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2358,Z6837,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7635 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4808 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,(R Z6124 u92 92),Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z6989,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3595,Z7761,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z741 15),(R Z4988 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1833 36),Z6336,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2840 127),Z7139,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3864⟩,⟨⟨(R u24 Z983 24),Z5311,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u106 Z2167 106),Z6624,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),(R Z7270 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4140⟩⟩,⟨⟨⟨Z158,Z4692,Z158,Z158⟩,⟨(R u90 Z1320 90),Z5972,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6881,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z7660 u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R Z4847 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7018 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3652,Z7794,Z3652,Z3652⟩⟩,⟨⟨(R u15 Z759 15),(R Z5043 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1957 102),(R Z6454 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z7186 u82 82),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,Z3922⟩,⟨⟨Z1064,Z5462,Z1064,Z1064⟩,⟨(R u106 Z2183 106),Z6682,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3100,Z7296,Z3100,Z3100⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5647,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨(R u36 Z2247 36),Z6746,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3165 127),Z7434,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4745 u72 72) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,Z6028,Z1400,Z1400⟩,⟨(R u49 Z2512 49),Z6921,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3452,Z7694,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z645 79),(R Z4899 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6218 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2698 u100 100),(R Z7052 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3756⟩,⟨⟨Z917,Z5100,Z917,Z917⟩,⟨(R Z2027 u104 104),Z6526,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R (R Z7233 u82 82) u92 92),Z2961,Z2961⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,Z5827,Z1181,Z1181⟩,⟨Z2300,Z6790,Z2300,Z2300⟩,⟨(R Z3224 u128 128),Z7474,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4773 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1482,Z6082,Z1482,Z1482⟩,⟨(R u113 Z2539 113),(R Z6974 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3555,(R Z7734 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z702,(R Z4933 u76 76),Z702,Z702⟩,⟨(R u36 Z1821 36),Z6284,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2787 102),(R Z7113 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3823⟩,⟨⟨Z969,Z5220,Z969,Z969⟩,⟨(R Z2104 u42 42),(R Z6576 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),(R Z7254 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4552,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1201 24),Z5864,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u102 Z2383 102),Z6845,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R Z7643 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4812 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u22 Z1520 22),Z6134,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2573 113),Z6999,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3615,Z7771,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),(R Z5006 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1837 36),Z6344,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2849 127),(R Z7145 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3874⟩,⟨⟨(R u24 Z987 24),Z5440,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u106 Z2171 106),(R Z6636 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3063 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4160⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4704,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5990,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6890,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R (R Z7667 u92 92) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z568,(R Z4854 u72 72),Z568,Z568⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7022,Z2647,Z2647⟩,⟨Z3668,(R Z7802 u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z763 15),(R Z5047 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1968 102),(R Z6464 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2914 49),(R Z7193 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z3980 u72 72)⟩,⟨⟨(R Z1072 u86 86),Z5487,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2187 106),Z6696,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7338 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4366,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1094 22),Z5702,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u36 Z2251 36),(R Z6754 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3189,Z7441,Z3189,Z3189⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4750 u72 72) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1411,Z6038,Z1411,Z1411⟩,⟨(R u113 Z2526 113),Z6935,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7703,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),(R Z4903 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6228 u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2719 49),(R Z7070 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩,⟨⟨Z940,Z5168,Z940,Z940⟩,⟨(R u36 Z2036 36),(R Z6542 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2986 u42 42),(R Z7238 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5832,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2342,(R Z6820 u92 92),Z2342,Z2342⟩,⟨(R Z3229 u128 128),Z7486,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4781 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1497,Z6096,Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6978 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,Z7739,Z3575,Z3575⟩⟩,⟨⟨Z711,(R Z4958 u76 76),Z711,Z711⟩,⟨(R u36 Z1825 36),Z6310,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2801 u86 86),Z7119,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3847⟩,⟨⟨Z973,Z5260,Z973,Z973⟩,⟨(R u106 Z2112 106),Z6588,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u90 Z3009 90),(R Z7259 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4638,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1260 u26 26),Z5870,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2388 102),Z6853,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3269 63),(R Z7652 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4834 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1532 90),Z6148,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),Z7004,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,(R Z7779 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5010 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨Z2859,(R Z7157 u104 104),Z2859,Z2859⟩,Z3880⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5450,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2175 106),(R Z6652 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3085,(R Z7281 u82 82),Z3085,Z3085⟩,Z4176⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4716,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6000,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2465,Z6899,Z2465,Z2465⟩,⟨Z3394,(R (R Z7671 u92 92) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z581,(R Z4858 u72 72),Z581,Z581⟩,⟨Z1629,(R Z6194 u82 82),Z1629,Z1629⟩,⟨Z2669,Z7034,Z2669,Z2669⟩,⟨Z3684,(R Z7821 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z768 15),(R Z5052 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6474 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2926 49),(R Z7199 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),Z5503,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2203,(R Z6714 u82 82),Z2203,Z2203⟩,⟨Z3124,Z7348,Z3124,Z3124⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1083 22),Z5508,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2224,Z6722,Z2224,Z2224⟩,⟨(R u63 Z3140 63),Z7391,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4732,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1366,Z6010,Z1366,Z1366⟩,⟨Z2493,(R Z6908 u82 82),Z2493,Z2493⟩,⟨Z3420,(R Z7679 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z618,(R Z4882 u72 72),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R Z7044 u82 82),Z2686,Z2686⟩,⟨Z3704,Z7834,Z3704,Z3704⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5058,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1983,(R Z6492 u92 92),Z1983,Z1983⟩,⟨(R u113 Z2946 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z5740,Z1167,Z1167⟩,⟨(R u36 Z2262 36),(R Z6762 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3199,Z7450,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z309 15),(R Z4760 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1416 u26 26),(R Z6056 u92 92),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2531 113),Z6943,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7718,Z3495,Z3495⟩⟩,⟨⟨Z671,(R Z4917 u76 76),Z671,Z671⟩,⟨(R Z1812 u100 100),(R Z6248 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),Z7080,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3769⟩,⟨⟨Z952,Z5187,Z952,Z952⟩,⟨(R u36 Z2047 36),Z6560,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u106 Z2994 106),(R Z7244 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4538,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5854,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2348,(R Z6832 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7592,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4802 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z6108,Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6984,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3585,Z7754,Z3585,Z3585⟩⟩,⟨⟨Z720,(R Z4965 u76 76),Z720,Z720⟩,⟨(R u36 Z1830 36),Z6328,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2826 63),Z7126,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3860⟩,⟨⟨Z980,Z5304,Z980,Z980⟩,⟨(R u106 Z2164 106),Z6608,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3037 63),(R Z7264 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4682,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,(R Z5962 u82 82),Z1273,Z1273⟩,⟨(R u102 Z2394 102),(R Z6866 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,(R Z7657 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),(R Z4841 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1550 u86 86),Z6166,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),Z7011,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3642,Z7785,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z755 79),(R Z5033 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z6440,Z1923,Z1923⟩,⟨Z2886,(R Z7177 u82 82),Z2886,Z2886⟩,Z3885⟩,⟨⟨Z1023,Z5459,Z1023,Z1023⟩,⟨(R u106 Z2180 106),Z6672,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3094,(R Z7288 u82 82),Z3094,Z3094⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4328,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5605,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2240,Z6729,Z2240,Z2240⟩,⟨(R u127 Z3162 127),(R Z7429 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4738 u72 72) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1390 u92 92),Z6020,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6914 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z7687 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z632 15),(R Z4894 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2695,(R Z7048 u82 82),Z2695,Z2695⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5094,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z6504,Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1177 u88 88),Z5750,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2280 106),Z6783,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3212,Z7458,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z346 79),(R Z4769 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,Z6072,Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6969,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7725,Z3505,Z3505⟩⟩,⟨⟨Z694,(R Z4922 u76 76),Z694,Z694⟩,⟨Z1817,Z6272,Z1817,Z1817⟩,⟨(R u22 Z2768 22),(R Z7110 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3793⟩,⟨⟨Z965,Z5214,Z965,Z965⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7248 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4543,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5858,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2364,Z6839,Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7637 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4809 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1514 22),Z6125,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),Z6990,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3596,Z7764,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z742 79),(R Z4990 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),Z6338,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2841 127),Z7140,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3866⟩,⟨⟨Z984,Z5431,Z984,Z984⟩,⟨(R u106 Z2168 106),Z6628,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4696,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 Z1321 90),Z5980,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7662 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z556 79),(R Z4848 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7019 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,Z7796,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z760 15),(R Z5044 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1959 102),(R Z6456 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z7190 u82 82) u92 92),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z1069,Z5463,Z1069,Z1069⟩,⟨(R u106 Z2184 106),Z6684,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3105,Z7302,Z3105,Z3105⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4358,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5648,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2248,(R Z6749 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3166 127),Z7435,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z247,(R (R Z4747 u72 72) u76 76),Z247,Z247⟩,⟨Z1401,Z6032,Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6927,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,Z7695,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4900 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R Z6220 u82 82),Z1712,Z1712⟩,⟨(R Z2699 u100 100),(R Z7056 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3758⟩,⟨⟨Z935,Z5116,Z935,Z935⟩,⟨(R Z2028 u104 104),Z6534,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R (R Z7234 u82 82) u92 92),Z2965,Z2965⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5828,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2303,Z6791,Z2303,Z2303⟩,⟨(R Z3225 u128 128),Z7480,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4776 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1494,Z6084,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R (R Z6975 u92 92) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,Z7735,Z3560,Z3560⟩⟩,⟨⟨Z705,(R Z4934 u76 76),Z705,Z705⟩,⟨(R u36 Z1822 36),Z6286,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2791 102),(R Z7114 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3829⟩,⟨⟨Z970,Z5221,Z970,Z970⟩,⟨(R Z2105 u42 42),Z6580,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u90 Z3006 90),(R Z7255 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1202 24),Z5865,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6846,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3266 63),(R (R Z7645 u92 92) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4826 u72 72),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1527 90),Z6136,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2593 u82 82),Z7001,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3616,Z7774,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z746 79),(R Z5007 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1838 36),Z6408,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2850 127),(R Z7152 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3875⟩,⟨⟨(R u24 Z988 24),Z5442,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u106 Z2172 106),(R Z6640 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,(R (R Z7276 u82 82) u104 104),Z3071,Z3071⟩,Z4168⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4708,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5992,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6894 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R (R Z7668 u92 92) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z577,(R Z4855 u72 72),Z577,Z577⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6186 u82 82) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2661 36),Z7027,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3670,Z7810,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z764 15),(R Z5049 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1969 102),(R (R Z6466 u92 92) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2917 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z3982 u72 72)⟩,⟨⟨(R Z1074 u86 86),Z5495,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2188 106),Z6704,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7341 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4368,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1095 22),Z5727,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2252,(R Z6755 u82 82),Z2252,Z2252⟩,⟨Z3194,Z7442,Z3194,Z3194⟩⟩,⟨⟨(R u102 Z291 102),(R Z4751 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1412,Z6040,Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z6936,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7707,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),(R Z4906 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6230 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z7071,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3762⟩,⟨⟨Z941,Z5171,Z941,Z941⟩,⟨(R u36 Z2037 36),(R Z6544 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7239 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4510,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1188 24),Z5833,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2343,(R (R Z6822 u92 92) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7487,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4782 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z6098,Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6980 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3578,Z7743,Z3578,Z3578⟩⟩,⟨⟨Z713,(R Z4960 u76 76),Z713,Z713⟩,⟨(R u36 Z1826 36),Z6312,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2806,Z7120,Z2806,Z2806⟩,Z3848⟩,⟨⟨Z974,Z5264,Z974,Z974⟩,⟨(R u106 Z2115 106),Z6592,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7260 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4640,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1262 90),Z5942,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2389 102),Z6854,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3270 63),(R (R Z7653 u92 92) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4835 u72 72),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1533 90),Z6152,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),Z7005,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R Z7780 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),(R Z5011 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z6426,Z1885,Z1885⟩,⟨(R u24 Z2872 24),Z7159,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3881⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5451,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2176 106),Z6656,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3086,(R Z7283 u82 82),Z3086,Z3086⟩,Z4180⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4718,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z6002 u104 104),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2476,(R Z6902 u82 82),Z2476,Z2476⟩,⟨Z3395,(R (R Z7672 u92 92) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z585,(R Z4878 u72 72),Z585,Z585⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z6196 u82 82),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨Z2678,Z7036,Z2678,Z2678⟩,⟨Z3686,(R Z7823 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z787 79),(R Z5053 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6476 u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2930 49),(R Z7200 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),Z5504,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2204,Z6716,Z2204,Z2204⟩,⟨(R u63 Z3125 63),Z7351,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4322,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1084 22),Z5587,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2236,(R Z6724 u104 104),Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R Z7423 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4733 u72 72) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,Z6012,Z1382,Z1382⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6909 u82 82),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3432,(R Z7680 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z619 15),(R Z4890 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6206 u82 82) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,(R Z7045 u82 82),Z2688,Z2688⟩,⟨Z3706,Z7835,Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5070,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6494,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z7222 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,Z5741,Z1168,Z1168⟩,⟨(R u106 Z2269 106),Z6768,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3200,Z7451,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z320 15),(R Z4764 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6944,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7719,Z3496,Z3496⟩⟩,⟨⟨Z678,(R Z4918 u76 76),Z678,Z678⟩,⟨(R Z1813 u100 100),Z6256,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),Z7102,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩,⟨⟨Z960,Z5209,Z960,Z960⟩,⟨(R u36 Z2048 36),Z6562,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z2995 90),(R Z7245 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4540,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5855,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2351,Z6835,Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7623,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4805 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1508 22),Z6112,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2550 49),(R Z6985 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,Z7759,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z731 15),(R Z4986 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1831 36),Z6330,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2834 127),Z7131,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3861⟩,⟨⟨(R u24 Z981 24),Z5307,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u106 Z2165 106),Z6612,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3045 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4130⟩⟩,⟨⟨⟨Z141,Z4684,Z141,Z141⟩,⟨Z1274,(R Z5964 u82 82),Z1274,Z1274⟩,⟨Z2401,(R Z6867 u104 104),Z2401,Z2401⟩,⟨Z3318,(R Z7658 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R Z4845 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R Z7016 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3647,Z7789,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z757 79),(R Z5034 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),Z6444,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7181 u82 82) u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3886⟩,⟨⟨(R u22 Z1025 22),Z5460,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2181 106),Z6676,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3096,(R Z7290 u82 82),Z3096,Z3096⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5628,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2241,(R Z6731 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7430 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4739 u72 72) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),Z6024,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2510 49),(R Z6915 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,(R Z7690 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z633 15),(R Z4897 u72 72),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6214 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),(R Z7049 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5098,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z6512,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1179 u88 88),Z5823,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6784,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3220,Z7459,Z3220,Z3220⟩⟩,⟨⟨(R u24 Z365 24),(R Z4771 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1478,(R Z6076 u104 104),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z6971 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z7730,Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z4926 u76 76),Z695,Z695⟩,⟨(R u36 Z1819 36),Z6276,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2774 u38 38),(R (R Z7111 u92 92) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3794⟩,⟨⟨Z966,Z5218,Z966,Z966⟩,⟨Z2095,Z6572,Z2095,Z2095⟩,⟨Z3002,(R (R Z7250 u82 82) u104 104),Z3002,Z3002⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4544,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5859,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6841 u104 104),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3261 127),(R Z7639 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,(R Z4810 u72 72),Z459,Z459⟩,⟨(R u22 Z1515 22),Z6130,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),(R Z6994 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3613,Z7766,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R Z4999 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1835 36),Z6340,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u127 Z2846 127),Z7143,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3868⟩,⟨⟨Z985,Z5432,Z985,Z985⟩,⟨(R u106 Z2169 106),(R Z6632 u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4698,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1324 90),(R Z5982 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6886,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7663 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z557 79),(R Z4851 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7020 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3665,(R Z7798 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z761 15),(R Z5045 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1960 102),(R Z6458 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z7191 u82 82),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R Z1070 u86 86),Z5484,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2185 106),Z6688,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3111,(R Z7333 u92 92),Z3111,Z3111⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4360,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5650,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2249,(R (R Z6752 u82 82) u92 92),Z2249,Z2249⟩,⟨Z3175,(R Z7437 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u22 Z259 22),(R (R Z4748 u72 72) u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1402,(R Z6034 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2524 49),Z6930,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7698 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),(R Z4901 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6222 u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R Z7061 u104 104),Z2700,Z2700⟩,Z3759⟩,⟨⟨Z938,Z5124,Z938,Z938⟩,⟨Z2029,Z6536,Z2029,Z2029⟩,⟨Z2966,(R (R Z7236 u82 82) u92 92),Z2966,Z2966⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4502,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5830,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2304,(R Z6818 u92 92),Z2304,Z2304⟩,⟨(R Z3226 u128 128),Z7481,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z375,(R Z4778 u72 72),Z375,Z375⟩,⟨Z1495,Z6088,Z1495,Z1495⟩,⟨Z2541,(R Z6976 u92 92),Z2541,Z2541⟩,⟨Z3561,Z7736,Z3561,Z3561⟩⟩,⟨⟨Z708,(R Z4954 u76 76),Z708,Z708⟩,⟨(R u36 Z1823 36),Z6292,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u102 Z2793 102),(R Z7116 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3830⟩,⟨⟨(R u24 Z971 24),Z5244,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2107 u42 42),Z6582,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7257 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4634,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,Z5867,Z1235,Z1235⟩,⟨(R u106 Z2386 106),(R Z6849 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3267 63),(R Z7647 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4827 u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1529,Z6140,Z1529,Z1529⟩,⟨Z2594,(R Z7002 u104 104),Z2594,Z2594⟩,⟨Z3618,Z7775,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R Z5008 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1842 36),Z6410,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u127 Z2852 127),(R Z7154 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3878⟩,⟨⟨(R u24 Z989 24),Z5443,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u106 Z2173 106),(R Z6644 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3075,(R (R Z7277 u82 82) u104 104),Z3075,Z3075⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4710,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5994,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6895,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R (R Z7669 u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z579,(R Z4856 u72 72),Z579,Z579⟩,⟨Z1606,(R (R Z6188 u82 82) u92 92),Z1606,Z1606⟩,⟨(R u36 Z2664 36),Z7029,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3680,Z7811,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z765 15),(R Z5050 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1970 102),(R (R Z6468 u92 92) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2920 49),(R Z7197 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3984 u72 72)⟩,⟨⟨Z1075,Z5497,Z1075,Z1075⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,⟨(R (R Z3122 u92 92) u128 128),Z7343,(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5728,Z1129,Z1129⟩,⟨(R u36 Z2259 36),(R (R Z6757 u82 82) u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3195,Z7444,Z3195,Z3195⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4753 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1413,Z6042,Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z6937,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z658 79),(R Z4909 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),(R Z6232 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2731 113),Z7072,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3763⟩,⟨⟨Z948,Z5178,Z948,Z948⟩,⟨Z2038,Z6548,Z2038,Z2038⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7240 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1190 24),Z5834,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2344,(R Z6826 u92 92),Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7567 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4783 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6100,Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z6981 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R Z7749 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z714,(R Z4962 u76 76),Z714,Z714⟩,⟨(R u36 Z1827 36),Z6314,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2814 63),Z7122,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3849⟩,⟨⟨(R u24 Z975 24),Z5265,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u106 Z2116 106),Z6596,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,(R Z7261 u82 82),Z3018,Z3018⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4648,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1265 90),Z5956,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2390,(R Z6856 u104 104),Z2390,Z2390⟩,⟨(R u63 Z3271 63),(R Z7654 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z512,(R Z4836 u72 72),Z512,Z512⟩,⟨(R u90 Z1538 90),Z6160,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),Z7007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,(R Z7781 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z751 79),(R Z5030 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),Z6428,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2875 24),Z7161,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3882⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5452,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2177 106),Z6664,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3087,(R Z7284 u82 82),Z3087,Z3087⟩,Z4184⟩⟩,⟨⟨⟨Z194,Z4720,Z194,Z194⟩,⟨Z1341,(R Z6004 u104 104),Z1341,Z1341⟩,⟨Z2477,(R (R Z6905 u82 82) u92 92),Z2477,Z2477⟩,⟨Z3412,(R Z7673 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z587,(R Z4879 u72 72),Z587,Z587⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6198 u82 82),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2680,(R Z7037 u82 82),Z2680,Z2680⟩,⟨Z3697,(R Z7824 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z788 79),(R Z5054 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6484 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4001 u72 72)⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),Z5505,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2214,(R Z6719 u92 92),Z2214,Z2214⟩,⟨(R u63 Z3126 63),Z7357,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4250⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23751 ok23751)
