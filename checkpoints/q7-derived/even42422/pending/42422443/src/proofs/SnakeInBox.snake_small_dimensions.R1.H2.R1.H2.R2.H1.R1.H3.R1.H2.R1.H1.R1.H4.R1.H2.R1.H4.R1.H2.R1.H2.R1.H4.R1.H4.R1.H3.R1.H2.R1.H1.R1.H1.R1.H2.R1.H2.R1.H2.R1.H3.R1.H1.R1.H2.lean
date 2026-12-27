import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25873 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 1062950674377801784) (lf 57349)) (node (lf 10994736881380117200906) (lf 95668786282536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751184) (lf 107758515421220) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991998988336) (lf 828743699055116308) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476770955) (lf 12214362166) (lf 1098992666073170000) (lf 11476770955)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 882810542271004722) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 882798990016725028) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 963875879145537600) (lf 1581121) (lf 1581121)) (node (lf 123160135155924) (lf 1062958370959122502) (lf 123160135155924) (lf 123160135155924)) (node (lf 8657838145) (lf 8117450189224807006246) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 113254932774936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 860290892316508172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 76972793561100) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 936857579513495600) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3506559) (lf 7674737355146901635140) (lf 1597575)) (node (lf 15839084684) (lf 123156577386536) (lf 15839084684) (lf 15839084684)) (node (lf 118211795902611) (lf 860285396503117862) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 7748461254658811691028) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474236461060) (lf 102265520750650) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737953558569) (lf 123157785346106) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 936849883938816056) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 945853783786012708) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691192343) (lf 8043708236831480463376) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 963883575726948428) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 1062972121162809418) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 846770192460939306) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 864783491727163420) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 105012756545548) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 9002812825677532119052) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 1098999263142838320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 13086851096) (lf 1062957271447568452) (lf 1613957)) (node (lf 131403384971431) (lf 8265069178910537269288) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 1099000915765919782) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 882786897804951572) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 1080980469741125716) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 16107044940) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191345281055680184474) (lf 1004411581708681284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 108858631045156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 119852807454744) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 1080987063388209228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990885) (lf 120959097700444) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 8707773023381373927466) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 15033171996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 860285395295158292) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177963) (lf 9002893890470824935436) (lf 16175177963) (lf 16175177963)) (node (lf 3277145) (lf 7748542335944778924082) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 10939367452) (lf 9002947967751213940810) (lf 13355901063)) (node (lf 11215908654132681310224) (lf 837765193303277614) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134704470319301) (lf 107758515421232) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 9002956945263654748180) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817677) (lf 864770297587531792) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311931) (lf 138552827412566) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767837) (lf 1062957277017636932) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 7674611237864660615206) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 12482723864) (lf 188431) (lf 188431)) (node (lf 860241) (lf 8855446079352376918102) (lf 860241) (lf 860241)) (node (lf 7852597349) (lf 7231790286609372577804) (lf 7852597349) (lf 7852597349)) (node (lf 3260715) (lf 101162049536048) (lf 3260715) (lf 3260715))) (node (node (lf 31339370061863) (lf 131948912148508) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412305) (lf 990896931314827284) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 1098955282677825548) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 7305793459875714990136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3309941) (lf 882808888037507132) (lf 548869)) (node (lf 12550758539) (lf 7600842277067709333544) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 122609103093796) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419347153) (lf 936830091722620948) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624369291) (lf 14228414548) (lf 9003074078436385194076) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 909832140035276850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 101158828245028) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 131951059927056) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788228421268288241696) (lf 1135012667535753280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553499295956) (lf 936859779543466058) (lf 138553499295956) (lf 138553499295956)) (node (lf 17249050817) (lf 891803992664358950) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830173) (lf 123151745384472) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921869) (lf 891789698409218060) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781927) (lf 765688909446594572) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 1098987168514752560) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 9663963152) (lf 909834883848290372) (lf 1335443)) (node (lf 26941189349415) (lf 7084387486198430908456) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 882810541465698342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 105564055633984) (lf 1171471) (lf 1171471)) (node (lf 1405158271937216536) (lf 113262583201856) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 104576584825608357357961242) (lf 1004411581171810364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 101162049536036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 8043744265628499492880) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 963886874261880908) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 1004423677142073424) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 7231925411090868355114) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 864786790262095900) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 1062972117002059788) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943787) (lf 8707691942095406694412) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 7305793456577180106802) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 117660831105048) (lf 8117504250012521594950) (lf 1105927)) (node (lf 1071961176664227982) (lf 8855392010868080934952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 882810541734133802) (lf 7852499029) (lf 7852499029)) (node (lf 16443547861) (lf 891794097059708948) (lf 16443547861) (lf 16443547861))) (node (node (lf 1187857) (lf 1080983768276009050) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 119860592590926) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 936856487451033668) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 111057654333476) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 11274616856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 8265096221399022469198) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990887) (lf 1098999268176199772) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1062942977796407338) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 1008906378532012060) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297806) (lf 882786897200971796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 7674755338759085572108) (lf 16980517101) (lf 16980517101)) (node (lf 3539291) (lf 7748569357542543196210) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92368641507460) (lf 783718705078321192) (lf 8707854105766852788298) (lf 92368641507460)) (node (lf 1466419) (lf 7896071250339426730030) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 122609103093808) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134904) (lf 9003074038853966594068) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3422724115) (lf 8264898028930557345808) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 131956428636256) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 1098986069003329604) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056383) (lf 936839987327270950) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 14227767320) (lf 1319063) (lf 1319063)) (node (lf 58829979623499) (lf 107764958093380) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693637) (lf 7748299120674179547148) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 909830483788398640) (lf 3506479) (lf 3506479))) (node (node (lf 57727649128485) (lf 1008919572671741980) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448785) (lf 1062954525352886292) (lf 5436448785) (lf 5436448785)) (node (lf 16040714415) (lf 891794094777729044) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 8117450199120411656248) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7674755365147364638780) (lf 1106053)) (node (lf 129205167055019) (lf 100066832859176) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 122609640030244) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541456) (lf 1062930883168043028) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 15944059559947) (lf 16107462768) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 945860937054306354) (lf 794711) (lf 794711)) (node (lf 68727329366109) (lf 114354578391076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116558232961156) (lf 8855301925681393827856) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305118368) (lf 8265096213702441074752) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778327) (lf 990902981514461258) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 7748569350945473429542) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346513) (lf 1080980466318344216) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 1004413776973873164) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584161833) (lf 891789696731316236) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 1062960569982206000) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 927831143100301328) (lf 8707800059272789360708) (lf 1409392645)) (node (lf 61026184060967) (lf 8265006128515753967656) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056095482002) (lf 909818389160517670) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 117658683621452) (lf 3154239499) (lf 3154239499)) (node (lf 12953526441) (lf 123158187999296) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439131) (lf 945860937725395004) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 891820483057057828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410069) (lf 8265123208911926280208) (lf 3825410069) (lf 3825410069)) (node (lf 125358554259650) (lf 1135023662652096588) (lf 125358554259650) (lf 125358554259650)) (node (lf 876645) (lf 1062972121565462608) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 7231970447087142141994) (lf 3490065) (lf 3490065))) (node (node (lf 10773348921001831055364) (lf 12214255644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465414) (lf 81370236092436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 846753702739410956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 882803390479368242) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9666409167489918418951) (lf 131954482479128) (lf 945864780378947654) (lf 9666409167489918418951)) (node (lf 62125695688745) (lf 100067235512366) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433429) (lf 990896932791222314) (lf 7852433429) (lf 7852433429)) (node (lf 2023667) (lf 8707773011286746021908) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849072140) (lf 783705503086870544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260044443) (lf 117661971955796) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 945863680263340100) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1062963868517138468) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 963862685005709336) (lf 51131384569877) (lf 51131384569877)) (node (lf 581701) (lf 8265123242996786741326) (lf 581701) (lf 581701)) (node (lf 1925315) (lf 134148204068959) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 97863514603568) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707362447522) (lf 1008911876090232860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436465229) (lf 1004411578487455764) (lf 5436465229) (lf 5436465229)) (node (lf 7584211047) (lf 8117504218126684389388) (lf 7584211047) (lf 7584211047)) (node (lf 3277149) (lf 9002947954557074407474) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11275468934) (lf 963862690173468712) (lf 8117513262709334491216) (lf 11275468934)) (node (lf 102816619585683) (lf 963865983540887598) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653364884) (lf 120952655151152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 909818389160312868) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 7895990169053459496976) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 9298023804341949300790) (lf 532543) (lf 532543)) (node (lf 105180088500219139439820828) (lf 1004417079401119814) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958111) (lf 7231925408891845099558) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 16107044888) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 666609717040283660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 747674506507878412) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 891820483057057840) (lf 3162419) (lf 3162419))) (node (node (lf 12416524455) (lf 981902372551442460) (lf 12416524455) (lf 12416524455)) (node (lf 6510223377) (lf 105014500835364) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913457) (lf 1062930883167944724) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178861) (lf 7674737348549831868472) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 936852083566051388) (lf 1597573)) (node (lf 15906201741) (lf 113260972589096) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020455122562727954) (lf 129755190755364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 7674647256766074994708) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 927841589735833654) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 12482871354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 1098983324385181746) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419804) (lf 882803388063301668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14228299908) (lf 1008885487811264528) (lf 14228299908) (lf 14228299908)) (node (lf 565315) (lf 8265123235300205346880) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 111063493050442) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 945847188192903206) (lf 3219847) (lf 3219847))) (node (node (lf 15100813457) (lf 1080987063388209176) (lf 15100813457) (lf 15100813457)) (node (lf 59928820162629) (lf 945832893937762316) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 76972793659404) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 1098992666072973360) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 92369915805720) (lf 9002956971651933814852) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 963862685006004264) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433491) (lf 1004418176765280294) (lf 7852433491) (lf 7852433491)) (node (lf 1675403390463279188) (lf 7453367392674450538516) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 11745239183) (lf 1008919577168183374) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 14227767372) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 1062954528037240892) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 990899676335603748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 105557411463192) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 1135024762163740748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 1004423677276291154) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7674728333653995716650) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 13825064988) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967755) (lf 1004396185324437524) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 7674728317161321299980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227987) (lf 8117459203021131530290) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1630343) (lf 1335324) (lf 9003074066341757288518) (lf 1630343)) (node (lf 35737416572945) (lf 116559910174766) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 105015708942384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 936830093333495828) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 1008885487810838544) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150619963546) (lf 138552693194836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398229021) (lf 1004423676336767044) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 129749620686884) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 864786790262095896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 860231) (lf 8265123246295321624660) (lf 860231) (lf 860231)) (node (lf 1597603) (lf 6124985642184786214924) (lf 1597603) (lf 1597603)) (node (lf 3424553) (lf 909828284765110320) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 116553870311452) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 936853735786283028) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 945832894541742092) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 9003001997752602951730) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 11678277678) (lf 990906274210873424) (lf 5033271307)) (node (lf 1089971177395601554) (lf 8855364992568851546158) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5839151175) (lf 129757338239024) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 91266444738596) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 7896134307331279798330) (lf 1581247) (lf 1581247)) (node (lf 139103322218715) (lf 1004423676470984774) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 9002812839971183280166) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 963875879145439256) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 860280996711710732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 134156258156740) (lf 891789696731217932) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309875) (lf 107759119401008) (lf 3309875) (lf 3309875))) (node (node (lf 58827831894059) (lf 1008926169741606940) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573265) (lf 12818186276) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084153393) (lf 7674593213570546450452) (lf 70926084153393) (lf 70926084153393)) (node (lf 3285391) (lf 8707773031077955321912) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 7305793462074738245692) (lf 90117)) (node (lf 12550791339) (lf 6862972514117985091624) (lf 12550791339) (lf 12550791339)) (node (lf 131955422773392) (lf 122608834625572) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991730552880) (lf 882786895388868628) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624254603) (lf 12483584058) (lf 9003074071839315427408) (lf 13624254603)) (node (lf 31339772796951) (lf 8265123225404600696878) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 1004410480989077554) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 936842186350477348) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 117657408552976) (lf 1220629) (lf 1220629)) (node (lf 35738222010417) (lf 981890277923455040) (lf 35738222010417) (lf 35738222010417)) (node (lf 1135030266232520916) (lf 1062972120894373958) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105597) (lf 882796793409601574) (lf 2105597) (lf 2105597))) (node (node (lf 2214830105) (lf 116553870311448) (lf 2214830105) (lf 2214830105)) (node (lf 44535388921925) (lf 882810539720867852) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 1062926485121433612) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 945864778902454320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3539327) (lf 891820485338775620) (lf 1204363)) (node (lf 129754989936780) (lf 131952670539816) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361361107) (lf 1004400584578973734) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 8117396136133673811988) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940491) (lf 927843788759089210) (lf 9731940491) (lf 9731940491)) (node (lf 35737953558553) (lf 131953878499386) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 882810542942093372) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 97863514603556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921751) (lf 8265069165716397735952) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 981897974504865868) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1098989367538212938) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457287) (lf 936842186350526506) (lf 3457287) (lf 3457287))) (node (node (lf 352291) (lf 1008898681950502940) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 76972794044428) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 129749620686896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 113262784528408) (lf 9003074065242245660740) (lf 10000375941)) (node (lf 855780147877691534) (lf 8855364989270316662824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 93464864096298) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 8707745989688981749780) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706439) (lf 1080981569252753494) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 16912449612) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 909834889686761540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 1062958370958917668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 981886983751221386) (lf 123151744991256) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127007486173319) (lf 1135030259721961548) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876163) (lf 120953259155548) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 936842187961401386) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 16107044892) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 860290892853379092) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484331) (lf 7453376395475658784780) (lf 16980484331) (lf 16980484331)) (node (lf 3359067) (lf 8117477217419641045042) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 113260637044764) (lf 945866979402203210) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 864786791067549742) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 117112149942421) (lf 108858027065392) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 9003001981259928535060) (lf 16577896633) (lf 16577896633))) (node (node (lf 14027071633) (lf 1080943082922541072) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 1062957271447494724) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056439) (lf 828753594659766310) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 12885426200) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 7305577262904345001996) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 1062950674377408560) (lf 3309867) (lf 3309867))) (node (node (lf 57727649128487) (lf 138546787221532) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434513) (lf 990873288258060308) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 9003074034455920082956) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 7453367412465659838520) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 90119) (lf 3342709) (lf 8707746011679214305340) (lf 90119)) (node (lf 15772115115) (lf 7822203205952626606120) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 114355585286180) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 945837291111579668) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624500363) (lf 14362894422) (lf 1099008059235991656) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 12214435894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272597) (lf 1004413779524010034) (lf 6510272597) (lf 6510272597)) (node (lf 9298289549712696230074) (lf 107756703318052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 138548129792016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96718788228421268288176160) (lf 8265069192104676802624) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1826911) (lf 1004417079669555274) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 7674755353052736733222) (lf 2105585) (lf 2105585))) (node (node (lf 2214797329) (lf 131948912148504) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 1004411577950584844) (lf 51132458688581) (lf 51132458688581)) (node (lf 15503777959) (lf 828739301008605196) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 936859778536783920) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 10939924496) (lf 8707773037675025088580) (lf 1597587)) (node (lf 26941189349391) (lf 864783492532666408) (lf 26941189349391) (lf 26941189349391)) (node (lf 8043744303020015894674) (lf 882796792805621798) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 7305757411287486660628) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 1008911880586788928) (lf 1140973575) (lf 1140973575)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357895706) (lf 909832140706365500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 882808885621522468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 8265105194513416765456) (lf 14429642887) (lf 14429642887)) (node (lf 5704884293) (lf 981901273039798348) (lf 5704884293) (lf 5704884293)) (node (lf 9445746397716005126304) (lf 114362027933776) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326221) (lf 7674647268860702900266) (lf 3326221) (lf 3326221))) (node (node (lf 1466531) (lf 95662612267036) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1098983321835044876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250187) (lf 7231970430594467725324) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 7453367409167124955186) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617368583) (lf 119859854393368) (lf 936857581124190278) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 8265105207707556298792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 1004410480452206634) (lf 6241820693) (lf 6241820693)) (node (lf 1135041812513980628) (lf 8707754996888236507156) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398541) (lf 1080987066810892384) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 936856481008582724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 945870276460675108) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477269) (lf 864783491727163416) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035945575395639430) (lf 8043744299713359953998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 1099000919389798492) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 846774590507466800) (lf 3195173) (lf 3195173))) (node (node (lf 127005875314855) (lf 105558217064476) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 1004410478975811604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 8117477196528920117260) (lf 16980484325) (lf 16980484325)) (node (lf 3178845) (lf 8117504239017405317170) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9664774276) (lf 11275624488) (lf 1062960569982451786) (lf 9664774276)) (node (lf 63225878470707) (lf 8265006131814288850990) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206549) (lf 114355585286192) (lf 134705007206549) (lf 134705007206549)) (node (lf 16510779576) (lf 91262686642212) (lf 16510779576) (lf 16510779576))) (node (node (lf 5570207763) (lf 8855193839290336739344) (lf 5570207763) (lf 5570207763)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 51132995575837) (lf 1099000917779185732) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 91266444820518) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 14362001432) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 122608834625599) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693605) (lf 666609717644263436) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 936852081955274800) (lf 3178801) (lf 3178801))) (node (node (lf 57728185999397) (lf 981901273039798300) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192781) (lf 1062930883168428052) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 909808493555646484) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 882806689014251576) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 909830485801779260) (lf 1138821)) (node (lf 8633913991695749628042) (lf 102265856147496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 120952655151140) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663525072) (lf 1098959680723877908) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 42333143932939) (lf 16912769148) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 990896933328093234) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 6979715108) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14228299922) (lf 927820693310636048) (lf 14228299922) (lf 14228299922)) (node (lf 1153027620231151800) (lf 8855392024062220468288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778319) (lf 990902975072010314) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 936839988938145830) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830161) (lf 1080981565829988376) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 936825694683004940) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282160193960349040680) (lf 909804095509233676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473729) (lf 945870276460675120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 9002947964452679057476) (lf 2483134469)) (node (lf 25841409253391) (lf 8855301938875533361192) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 909818390569893926) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 846758100785922068) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 123156241842252) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897448) (lf 131954281152576) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 990896933999181884) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 909834881834975268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 8855446040869469945872) (lf 3959660571) (lf 3959660571)) (node (lf 116561454579844) (lf 981902372551442508) (lf 116561454579844) (lf 116561454579844)) (node (lf 942181) (lf 1098992671106433104) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 8117414162626811232298) (lf 3522833) (lf 3522833))) (node (node (lf 10773348921001831055364) (lf 12482723868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 122605478903828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8707709956493916209164) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 8707746006181656166450) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 138549404860440) (lf 990900776652734534) (lf 1171591)) (node (lf 35737416622097) (lf 102266258800686) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045637) (lf 1062954526829281322) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 9002920916466635718676) (lf 2023655) (lf 2023655))) (node (node (lf 10035389090458612408334) (lf 9663873040) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 7010609527555859234970) (lf 119860995244116) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 1004418178778546244) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 1098992666072973348) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 1008898681950502936) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047012421) (lf 8855446074954330406990) (lf 7047012421) (lf 7047012421)) (node (lf 1925283) (lf 1099008064269221996) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1062947375842476080) (lf 3326245) (lf 3326245))) (node (node (lf 8486285992611741450374) (lf 1080969471201902620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 909832138022010900) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 936825695286984716) (lf 7584211023) (lf 7584211023)) (node (lf 3293533) (lf 945853785262669874) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11275468932) (lf 1008898686447255592) (lf 945870277937086544) (lf 11275468932)) (node (lf 133603213631667) (lf 981880382318805038) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 122610311200816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 936839987327189028) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 8264925050528321617936) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 981884780365316150) (lf 516155) (lf 516155)) (node (lf 105181121531399715726983196) (lf 945864779774967878) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958079) (lf 7453286337776762372134) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 16912449560) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 105012755988492) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443613413) (lf 76969035464716) (lf 16443613413) (lf 16443613413)) (node (lf 3195187) (lf 909834881834975280) (lf 3195187) (lf 3195187))) (node (node (lf 12349415590) (lf 1008923970718318620) (lf 12349415590) (lf 12349415590)) (node (lf 7583965201) (lf 122606686879780) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 1098959680723779604) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 891813888269008952) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 8707800054874742849596) (lf 1138823)) (node (lf 15906349197) (lf 116559507521576) (lf 15906349197) (lf 15906349197)) (node (lf 102158438020456222074355730) (lf 129749620613156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 801722104512135188) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797105876965343236) (lf 1008906383028650038) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696345) (lf 882806688410271800) (lf 696345) (lf 696345)) (node (lf 114852675792889672658419772) (lf 891810587452260388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 1080943082922934288) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 8855446067257749012544) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 111057654505546) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 990883184466690086) (lf 3260675) (lf 3260675))) (node (node (lf 15101075617) (lf 1135030259721961496) (lf 15101075617) (lf 15101075617)) (node (lf 44535388872717) (lf 990896930777956364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1062926485121531916) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 115455700910128) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 107214061027352) (lf 990899677141106756) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 981877083783921704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 1004423674323501094) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 7674728321559367811092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 1080977171206242382) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 14362001484) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 1098983325056270396) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 107759119400996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 113254932381720) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1008926169741606988) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 115461539561554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 882798992432857130) (lf 3391773) (lf 3391773))) (node (node (lf 30239724199943) (lf 14227767324) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300559) (lf 105013292957716) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 8117450174931155845132) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3277139) (lf 8707755013380910923826) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 100066497314844) (lf 8117504252211544850506) (lf 11208351879)) (node (lf 62126769446953) (lf 123156980039726) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330785989) (lf 101161445556272) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 8707800032884510294036) (lf 16577880247) (lf 16577880247))) (node (node (lf 14026940559) (lf 1080943082922508304) (lf 14026940559) (lf 14026940559)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 107764958167108) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 134148204068900) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1008901980485435416) (lf 270351) (lf 270351)) (node (lf 663621) (lf 8855446078252865290324) (lf 663621) (lf 663621)) (node (lf 8929278100447367282850) (lf 666609713886167052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 936849882931986480) (lf 3162411) (lf 3162411))) (node (node (lf 26940786663461) (lf 117653516156956) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 936830092729516052) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 990868890815528972) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 1062947375842918450) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 11677491246) (lf 8707854109065387671632) (lf 5033517067)) (node (lf 1089973376418857106) (lf 7896161322331974303790) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 134153237332016) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 1062940778772611108) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 105562780467216) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 8265105217603160948794) (lf 1564859) (lf 1564859)) (node (lf 139103053766869) (lf 108864469794886) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067521) (lf 828753597881057318) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 1008911876090232856) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 105012756086796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 909804095509135372) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1062957271447273520) (lf 3424567) (lf 3424567))) (node (node (lf 10994520702000933650442) (lf 1135026961187029020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132505178595473) (lf 6375735332) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 747678908983590932) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408241) (lf 936849884542795832) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 7453367414664683094076) (lf 155653)) (node (lf 11745452171) (lf 7084333443002902364200) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898670224) (lf 111063492804644) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279994892218925104) (lf 891794094777827348) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 11476787339) (lf 12886237248) (lf 1062964968028962898) (lf 11476787339)) (node (lf 30239992635415) (lf 8855446057362144362542) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 891817741525762098) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 93465468026916) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496403) (lf 119856431841296) (lf 15944596496403) (lf 15944596496403)) (node (lf 96716463925156082222497824) (lf 1008911876090331200) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138553499295962) (lf 1098987168514957382) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050865) (lf 7453376409769309945894) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 117653516156952) (lf 2214830097) (lf 2214830097)) (node (lf 51132727140427) (lf 882782499154460684) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911015) (lf 747674507178983436) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 108858631045168) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 107212047581200) (lf 7674755369545411149892) (lf 1335435)) (node (lf 15839232140) (lf 138549740404776) (lf 15839232140) (lf 15839232140)) (node (lf 120410819158163) (lf 860288695038050342) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 828743702276407316) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940485) (lf 1008908582051905594) (lf 9731940485) (lf 9731940485)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978123) (lf 882808887433527356) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245805) (lf 1098976173398310948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 7896161305839299887120) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 1008919572671742028) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 945870277333106768) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 93465468076074) (lf 3178765) (lf 3178765))) (node (node (lf 417827) (lf 1080956277062172700) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 1062954524816015372) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 7453313345080875483148) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 134148204068912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 116561319460888) (lf 7674755370644922777670) (lf 13221601413)) (node (lf 1071961176664260774) (lf 7896161319033439420456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 860285396771553322) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 9002893894868871446548) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892968591) (lf 1135024764781297750) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029609626) (lf 909834883244310596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 936859778536783908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944730714125) (lf 138546786828312) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442498) (lf 1135039055815114828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8707800044979138199594) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 16912449564) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 1004406080929234964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 7674737324360576057356) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391835) (lf 909824988243640370) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342585991) (lf 123156241842204) (lf 8707809069770579001418) (lf 11342585991)) (node (lf 11216124826914795094032) (lf 7600923345159537033262) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319253) (lf 122608834625584) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248985273) (lf 1062930883168501780) (lf 17248985273) (lf 17248985273))) (node (node (lf 936836693155233932) (lf 6420223621556246741008) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555702301) (lf 1062972120760156228) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056431) (lf 846767993437683750) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 622616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 9298167939321234718810) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047258149) (lf 7453151215494289850380) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1098979471933243440) (lf 3326251) (lf 3326251))) (node (node (lf 57728185999399) (lf 954876376337989660) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223437) (lf 1004423673115541524) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 81367081975828) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 7674728341350577111096) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 7674737350748855124028) (lf 155659)) (node (lf 15771984011) (lf 8264925063722461151272) (lf 15771984011) (lf 15771984011)) (node (lf 50033618231379) (lf 115461539381284) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507124990160) (lf 990873288056373268) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 113261912113206) (lf 101717107957927) (lf 101717107957927)) (node (lf 712789) (lf 936853737799548978) (lf 712789) (lf 712789)) (node (lf 2072701) (lf 108856349163556) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 7896071233846752313360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96718788228421268019740704) (lf 8855365002464456196160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 794719) (lf 945866978798223434) (lf 794719) (lf 794719)) (node (lf 2105569) (lf 909818391173873702) (lf 2105569) (lf 2105569))) (node (node (lf 4362346521) (lf 1008919572671741976) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 909832137485139980) (lf 59928551710789) (lf 59928551710789)) (node (lf 1108016365720617126) (lf 846753699786522636) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 990902974870536240) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 9664225296) (lf 8117504248913009967172) (lf 7158066364012550996100)) (node (lf 61026184060971) (lf 7822284270745919422504) (lf 61026184060971) (lf 61026184060971)) (node (lf 8929188018558074372242) (lf 1004410480183771174) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 7453331363877431509012) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 1080969474624847936) (lf 3154255887) (lf 3154255887)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 936853738470637628) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 909830483788398628) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 8855401004873196158992) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943859833552900) (lf 1008922871206674508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564843680) (lf 114356189388880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375377) (lf 801734199140040746) (lf 3375377) (lf 3375377))) (node (node (lf 1315073083908046852) (lf 1008901980485435420) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100344827939109294114947084) (lf 1098955282677751820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 7453331359479384997900) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 7674728338052042227762) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 123158389325848) (lf 8707800060372300988486) (lf 2617434119)) (node (lf 35737416622121) (lf 8265123222106065813544) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433477) (lf 1004411579963850794) (lf 7852433477) (lf 7852433477)) (node (lf 7986798647) (lf 9002902902068126203924) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035244966473436872716) (lf 1135030262339436640) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 138001260109995) (lf 131955220676686) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817037) (lf 1004417079266902084) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 990906273405468708) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 92364077334552) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 8265105228598277226574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892515) (lf 129749620686943) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 882803388063301680) (lf 3227941) (lf 3227941))) (node (node (lf 127005875364007) (lf 954868679756480540) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 891817739512496148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 909804097522712588) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195229) (lf 936846586007912498) (lf 3195229) (lf 3195229)))) (node (node (node (lf 92368641507460) (lf 864783498371137576) (lf 1098989367538286666) (lf 92368641507460)) (node (lf 11289920813158002606098) (lf 8855301942174068244526) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 115455096930352) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181884600) (lf 828753594659684388) (lf 17181884600) (lf 17181884600))) (node (node (lf 5570453523) (lf 95667175669776) (lf 5570453523) (lf 5570453523)) (node (lf 138551351550138) (lf 138554572243056) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718491165) (lf 1004413780866187334) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 1062940778772693030) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 14630469656) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 134153237332063) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852564549) (lf 8707529812508821061644) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 103361072824368) (lf 3211569) (lf 3211569))) (node (node (lf 57728186064937) (lf 1008922871206674460) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843418129) (lf 1062972117538930708) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 936830091722522644) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 8707746009480191049784) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 8707773033276978577468) (lf 1204357)) (node (lf 12684976269) (lf 105564391079976) (lf 12684976269) (lf 12684976269)) (node (lf 102157552558725185994768402) (lf 122610311200804) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626565) (lf 864791194952532022) (lf 42332338626565) (lf 42332338626565)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712729) (lf 1004423675128807474) (lf 712729) (lf 712729)) (node (lf 68727329235005) (lf 129749620228132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558232961156) (lf 963849490866470928) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231151776) (lf 8265105220901695832128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843423) (lf 1004423676739420234) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 8707800042780114944038) (lf 17248821441) (lf 17248821441))) (node (node (lf 6510092321) (lf 1008926169741606936) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 1004417075508805644) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 936825693676109836) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 114356189265968) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 8117513256112264724548) (lf 4630618117)) (node (lf 61026049810471) (lf 9298023796645367906344) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820755) (lf 1004413778718703654) (lf 6241820755) (lf 6241820755)) (node (lf 13724936101522781798484) (lf 8707709960891962720276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 131952334995532) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 990895278490615868) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653501) (lf 936856480001851428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 95660598853656) (lf 6107144219) (lf 6107144219)) (node (lf 125357547602052) (lf 1008923970718318668) (lf 125357547602052) (lf 125357547602052)) (node (lf 876647) (lf 1098992666073096272) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 9002857878166480322602) (lf 3277077) (lf 3277077))) (node (node (lf 1315106069256880132) (lf 12885426204) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 860278798225293332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 7305793435686459179020) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 9002893911361545863218) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1237127) (lf 138551552344088) (lf 1062958370959196230) (lf 1237127)) (node (lf 62126769446959) (lf 105564793733166) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 1098983323848310826) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023639) (lf 7748569341049868779540) (lf 2023639) (lf 2023639))) (node (node (lf 10035389090458612408332) (lf 864770297587499024) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 990899682979577924) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 115455700910116) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 1080956277062172696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 663623) (lf 8265105231896812109908) (lf 663623) (lf 663623)) (node (lf 1990851) (lf 1099008059235991647) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1098976173398310960) (lf 3162407) (lf 3162407))) (node (node (lf 8486322021408760414342) (lf 1135012667535654940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 909808494965243924) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 8707800028486463782924) (lf 7584210991) (lf 7584210991)) (node (lf 3342685) (lf 9002956961756329164850) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1138699) (lf 1080956280485314600) (lf 8707809073069113884752) (lf 1138699)) (node (lf 837769598262853778) (lf 1008901980485681198) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653250196) (lf 6980100144) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 945847186716147748) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 8855220860888101011472) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 864793388137316410) (lf 516151) (lf 516151)) (node (lf 105181121531399715726917660) (lf 1004418178912763974) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445859000902036996286) (lf 7674647266661679644710) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 100060658843672) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 76972189581324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676933) (lf 846753699786424332) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 936856480001851440) (lf 3227955) (lf 3227955))) (node (node (lf 1400875) (lf 1080981565829988380) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 105014769303588) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 747678905225494548) (lf 62129722695729) (lf 62129722695729)) (node (lf 3260781) (lf 7674755362948341383224) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 9002947960054632546364) (lf 1204359)) (node (lf 12617859212) (lf 117659019165736) (lf 12617859212) (lf 12617859212)) (node (lf 120410953392339) (lf 134153237332004) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 9002812830075578630164) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474236461066) (lf 1080963977066709046) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794649) (lf 1004411580903374904) (lf 794649) (lf 794649)) (node (lf 114852675792889672658288700) (lf 909824986230177828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910035) (lf 7822347307946563190800) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1062960575552520266) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 1062940778773151782) (lf 3285391) (lf 3285391))) (node (node (lf 123158188531856) (lf 783718697226534940) (lf 123158188531856) (lf 123158188531856)) (node (lf 59929625501773) (lf 990868890211549196) (lf 59929625501773) (lf 59929625501773)) (node (lf 7181262891) (lf 7231925394598193938444) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 120953259130928) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 105564055535640) (lf 8707854102468317904964) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 1008898681950797864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 105014501376038) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955302996) (lf 7748515297854340235284) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 11745222795) (lf 963886881576763476) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 14630469708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 891820491177246788) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 116553869918232) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 1080983764853276748) (lf 5839118407) (lf 5839118407)) (node (lf 1892581) (lf 115455701016658) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7674755355251759988778) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 14362001436) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 81370236190740) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 882782499758440460) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293523) (lf 9002902918560800620594) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 102265520603164) (lf 936859780147445834) (lf 13355835527)) (node (lf 62125695639569) (lf 131953073193006) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206611) (lf 105015977410608) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 9002947938064399990804) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 783705503086903312) (lf 10805715085) (lf 10805715085)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 53332555767885) (lf 107759119622212) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105583) (lf 1099008059235991588) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 1080959575597105176) (lf 778273) (lf 778273)) (node (lf 7047094341) (lf 9298167936022699835476) (lf 7047094341) (lf 7047094341)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 945857082320945200) (lf 3195179) (lf 3195179))) (node (node (lf 31338833174565) (lf 119852807847964) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 945860935041040404) (lf 5436465169) (lf 5436465169)) (node (lf 16175194319) (lf 8707854071681992327180) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 1098976173398753330) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 864786790463569966) (lf 9003002014245277368400) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 8265096203806836424750) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 134148203995184) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 1098969576328445988) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 9664299024) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 927847081589702720) (lf 1564855) (lf 1564855)) (node (lf 139103322218709) (lf 108858631249990) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969249) (lf 7453367402570055188518) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 1080969471201902616) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 76972189679628) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274567) (lf 936825693676011532) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1098986069003108400) (lf 3506487) (lf 3506487))) (node (node (lf 10994736881380318601250) (lf 1080987063388209180) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132506252353681) (lf 105015977410596) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991999184944) (lf 7674611227969055965204) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3457393) (lf 9002947957855609290808) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 7674728343549600366652) (lf 286725)) (node (lf 15772016811) (lf 783718699239850024) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 111057050353700) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107217) (lf 909808493555744788) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476885643) (lf 1335372) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 65424633258023) (lf 102266795671606) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 1004411580500721714) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 97859890708516) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496389) (lf 123154966773776) (lf 15944596496389) (lf 15944596496389)) (node (lf 96718788228421268288241712) (lf 1080969471202000960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 138553297944788) (lf 1099000917913403462) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050849) (lf 7674737338654227218470) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 119852807847960) (lf 4362346525) (lf 4362346525)) (node (lf 59928820162635) (lf 1004410478438940684) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781959) (lf 747674510937079820) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 1062958370958917680) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 89619861569552) (lf 8117477227315245695044) (lf 1597579)) (node (lf 1433647) (lf 819747496258879528) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1004403883113906214) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 8707691946493453205524) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174300680324) (lf 1080966176089964602) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737953443865) (lf 12885524544) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398212635) (lf 1004410481660166204) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 882806686598234148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 8265096187314162008080) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1080977167783411788) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 990906273606893648) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244301) (lf 6936777505910978658346) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 11677319196) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1062926485121916940) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8117396131735627300876) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 1099008059235991600) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 117658683621400) (lf 8707773038774536716358) (lf 13221666949)) (node (lf 1071961176664260750) (lf 8265096200508301541416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820741) (lf 860290894329774122) (lf 6241820741) (lf 6241820741)) (node (lf 16980549845) (lf 7674737328758622568468) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842263877932630150) (lf 1008926174237950042) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393259) (lf 117661569302606) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 1004413780731969604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 990902974870536228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025429) (lf 783718697226534936) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583311200390) (lf 7896161339924160348238) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925351) (lf 1062972122370768988) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 945849387216158762) (lf 3522847) (lf 3522847))) (node (node (lf 127005338443943) (lf 864791188308672540) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191291231262545068174) (lf 882810540257738772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 891789699013197836) (lf 16175177957) (lf 16175177957)) (node (lf 3490139) (lf 9002920932959310135346) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342585989) (lf 131952334995484) (lf 990902975675990090) (lf 11342585989)) (node (lf 11216124835161333628944) (lf 7822284274044454305838) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134705007206597) (lf 111057050353712) (lf 134705007206597) (lf 134705007206597)) (node (lf 17181884660) (lf 1098959680724336660) (lf 17181884660) (lf 17181884660))) (node (node (lf 1204243) (lf 7084306408210998558736) (lf 1204243) (lf 1204243)) (node (lf 12953559227) (lf 138553095848026) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057693) (lf 1098986074036666436) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 882796790993518630) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 13825064984) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 122606687084582) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852630117) (lf 7674512144379207122956) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 882808885621522480) (lf 3359023) (lf 3359023))) (node (node (lf 31339370061861) (lf 963883575726948380) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965261) (lf 81370840555540) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 882786895388770324) (lf 16040911023) (lf 16040911023)) (node (lf 3260771) (lf 7748515317645549535288) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 891816087292264508) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 8855220874082240544808) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 115455096930340) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837136) (lf 81370840170516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167513) (lf 936846585403932722) (lf 5839167513) (lf 5839167513)) (node (lf 70926889558125) (lf 111055640854564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10000416900) (lf 8265006115321614434320) (lf 10000416900) (lf 10000416900)) (node (lf 106115557171361) (lf 7896161332227578953792) (lf 106115557171361) (lf 106115557171361)) (node (lf 778331) (lf 1004418179181199434) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 8707773021182350671910) (lf 2105537) (lf 2105537))) (node (node (lf 6509830169) (lf 1080977167783411736) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 909804096918732812) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274537) (lf 882782497342357516) (lf 7047274537) (lf 7047274537)) (node (lf 3408193) (lf 111057654333488) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 89619861962768) (lf 936856481612562500) (lf 1089541)) (node (lf 26941189316623) (lf 7896071247040891846696) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206032956583854226) (lf 1004411579695415334) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 7674692292762348781588) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 116553870311459) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 119859653066816) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 936852082962071612) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 936852081955274788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 963870385950048390) (lf 9298122862643030704144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 1080980466318344268) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 1062963868517261392) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 9002812842170206535722) (lf 3457297) (lf 3457297))) (node (node (lf 1315106069458231330) (lf 1080959575597105180) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 105013292859412) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7674692288364302270476) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 7748515314347014651954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 131952334995480) (lf 9002947965552190685254) (lf 4765048839)) (node (lf 26941189333009) (lf 8855446054063609479208) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704818709) (lf 936842187357421610) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 909808495569223700) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389090457605750796) (lf 79166716444688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 138001260109979) (lf 138552290541646) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 945863686705791044) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 114356189265956) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 954855485616750616) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436399685) (lf 9298122896727891165262) (lf 5436399685) (lf 5436399685)) (node (lf 1990891) (lf 134153237332072) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 936846584397054000) (lf 3260709) (lf 3260709))) (node (node (lf 6715398561535624495238) (lf 963875879145439260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 891794096455729172) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8707773006888699510796) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 8707800049377184710706) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11275387012) (lf 92369916100648) (lf 9003074068540780544074) (lf 11275387012)) (node (lf 11289920815357025861650) (lf 9298023799943902789678) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 122609640030256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181868216) (lf 882796790993436708) (lf 17181868216) (lf 17181868216))) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983244) (lf 936857580520210502) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023615) (lf 6936777503711955402790) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 15033171992) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 860268902083624972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852564517) (lf 9002677717688710758412) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 1062952873400696880) (lf 3244337) (lf 3244337))) (node (node (lf 10920940896786848227366) (lf 1135023662652096540) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7584096337) (lf 1098983322371915796) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 81370840072212) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342697) (lf 7453376419664914595896) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 8117504244514963456060) (lf 1335429)) (node (lf 15906349227) (lf 11274911784) (lf 15906349227) (lf 15906349227)) (node (lf 102158438002440724053245970) (lf 12818645028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 100066497495094) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925158) (lf 105565599039546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794709) (lf 1062954527366152242) (lf 794709) (lf 794709)) (node (lf 68726792364093) (lf 134148203610148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558232961156) (lf 981863889644388368) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119008) (lf 8855401031261475225664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827035) (lf 111057654333503) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 9002947947960004640806) (lf 3162371) (lf 3162371))) (node (node (lf 12953329809) (lf 1135026961187029016) (lf 12953329809) (lf 12953329809)) (node (lf 51132727140421) (lf 945860934504169484) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742795) (lf 990868890009862156) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 1062963868517138480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 13086457880) (lf 945863680867319876) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 927833887450169384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933445) (lf 945860936248999974) (lf 5704933445) (lf 5704933445)) (node (lf 1675407238955417684) (lf 7305793440084505690132) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 9731956871) (lf 981897979403911246) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 13825065036) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 105015977771068) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224522429) (lf 945863679390810148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 229400) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 1080981565829988428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 990907373118521426) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 7453367404769078444074) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 622620) (lf 1368103) (lf 1368103)) (node (lf 114912858300615) (lf 860280997248581652) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 7453367388276404027404) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162451) (lf 7748524321546269409330) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1368199) (lf 92369915805724) (lf 1098987168515031110) (lf 1368199)) (node (lf 62125695688721) (lf 11677564974) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 105015306240048) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023607) (lf 8117504222524730900500) (lf 2023607) (lf 2023607))) (node (node (lf 9731956877) (lf 954842291477086224) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029082) (lf 131955623329876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 990899676537126980) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 120953259130916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 11677319192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047094343) (lf 8855401042256591503444) (lf 7047094343) (lf 7047094343)) (node (lf 1990819) (lf 666609713080860684) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 882806686598234160) (lf 3211559) (lf 3211559))) (node (node (lf 8486322024707295297670) (lf 113254932774940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523155985) (lf 1004413777510744084) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 9002947933666353479692) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 990889781536456754) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 11677319203) (lf 9002956978249003581520) (lf 2885787659)) (node (lf 1089973376620322978) (lf 1080959575597350958) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 129749620613168) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 990883183660941348) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 8265006138411358617658) (lf 516143) (lf 516143)) (node (lf 123709890978005) (lf 990900776048754758) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067569) (lf 801732000116785190) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 105558217064472) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 1004393985764278284) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 882782497342259212) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 990899676335603760) (lf 3277107) (lf 3277107))) (node (node (lf 32438747488267) (lf 1135024762163740700) (lf 32438747488267) (lf 32438747488267)) (node (lf 132506252353743) (lf 93464864047140) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 7453232284685629177876) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342701) (lf 909828286778523704) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1062952873401057340) (lf 1335431)) (node (lf 15839232170) (lf 119858042454056) (lf 15839232170) (lf 15839232170)) (node (lf 133605092925651) (lf 105014500917286) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 7231952420594004721684) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474035109892) (lf 864793393975787578) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 1549291054145634328) (lf 1004413779926663224) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672121417788) (lf 936846584397053988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910023) (lf 7896134284241535614992) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 954876376337989708) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1062960569982378058) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 1098969576328986662) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 11274616860) (lf 303139) (lf 303139)) (node (lf 51132727140365) (lf 1004423672578670604) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960235) (lf 7674647252368028483596) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 1062970465587003440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1220741) (lf 10939367448) (lf 9003002007648207601732) (lf 1220741)) (node (lf 96218744414351) (lf 1080956277062467624) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 1098983323579875366) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549875) (lf 8117450179329202356244) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 1008922875703066708) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 15033172044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 891820484734795844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 936857579513495588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 117653515763736) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 1135026961187029068) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 1062964968028889170) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 909820590197129258) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120685952419553314) (lf 14630469660) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967695) (lf 122605479002132) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091627) (lf 8707745985290935238668) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342675) (lf 7674755359649806499890) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 105564055535644) (lf 8707800062571324244042) (lf 11208417415)) (node (lf 62126769446929) (lf 138550143057966) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 107764957872176) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 9663905808) (lf 14026940557) (lf 14026940557)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057749) (lf 122608700686404) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 7453250308979743342630) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 12214255640) (lf 221199) (lf 221199)) (node (lf 860229) (lf 8265123247394833252438) (lf 860229) (lf 860229)) (node (lf 7315726437) (lf 6936642381429482881036) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 990893079265738800) (lf 3244331) (lf 3244331))) (node (node (lf 57727112241189) (lf 123151745384476) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192783) (lf 1004418175557320724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1062926485121990668) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 9003074055346641010738) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 1062963868517335120) (lf 10403029131)) (node (lf 1499191) (lf 8855392014166615818286) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 860290894866645042) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 801734195516096548) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 113259361976336) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 954868679756578880) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520916) (lf 122608834904134) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8657969217) (lf 7674728331454972461094) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 1135012667535654936) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 860285394758287372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047274535) (lf 990868890009763852) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 909835981346619440) (lf 3522871) (lf 3522871))) (node (node (lf 10994736874783047434250) (lf 1135030259721961500) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429430990) (lf 107764957872164) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225344864161882050265136) (lf 765693307493105684) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3482023) (lf 8707854095871248138296) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p25873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbec8ac41138a2e044a18bc19b062d452e0d3914aa11f0c8484751538352454a8a2c2fb2289453e193914ea243064c89051358b3a44d28b4c197224d44461929110a22b18c488a5103864a440a866c3192199438e2b590e2a1cf0164873510b864a442a19ac3210669430e19090c282330bfc08c424585fe0912125c2ff04950f3628d83cc897f145c25f433386420cca19cc32106710cc6190833087030c941c0437b864a0dea1bcc32506f10f1e28d83c6878b146c1e243cb8a360f2a14bc2fd052d0a6e17e829a853b0bf414e4429864e10a216dc2fb05b50b5617d82d485a70bec16941d5834e07520e8c1a703a1075e0d381d684eb06ac13a4279835609e2218c327086110ae193842a839f069c0e7434b86460d2a244c5190911121e28c8486890b1464242429585fa0a5214cc2fd053109f60d5827c84ef06ac13b427b835609ea109c1a904250d36191834c86930c8c1a4434586460d121a3c323068d0df6192837c86ff0c941bf442f864e10ba240c5190901120e28c848286270be4189431185f20c42294c5150a51131e28b84c68987145c26144c18a2e1302262c5170989149e28a85268a4b1454292452b8a2a14aa8a8c32322d1452619391488ab315648a850c98a32432287ac1ab21e9436617e90d8866f011c19b51758bbe1842407c0f5022d01a612180c1017201a23acc80f0eb11dee407877aa2e7016c0c0516fa2de18e28b8c5df0c1545be3d08808a2db15d419c516b827e044a8b4c0630b160d328b3c0c1017a00b28b2c4fd0a51458e21c8451089a38f28b0c2ff017204628afc18705be055e0998156a2bb06243f1915b82ae1cfe3cc873e881b04dc33b840d0951456633f82d4a2af176c2ec855aa073391421d9038a2ab1b6c37186c0a2a70c942d7855aa2a3152c01081d485af0bec16b47658f161d928a7c0f5085d45362c4914b80ae07528a4c5170a3210a22c4c5890b0a1bd28a3c20305a909b60d2826c885b0c9c07a842ca28b19fc16b50f98e0a43e28a1c327085908ee056823a85b30bec16c424985fe09220fdc1a300ee07ea8a0c245227f179c2f1855a8403068c03b8200862f1c5418b4dcb9b9644fc6dd838d1bb944fe6e5913f071636fa89fc3911b97373c6e583a31b6d44f637186d90cd944ee37b869ca2730e4c1c7903ca26f00d48995135834601ec10051338ad20cb23d0c7d70f411cd639a810a8e6f1f5c39b51318a8e152434550a38b16428a897c7090d8d44b61fa8193015a1cbe3ee87ff0e5e034a895c71503360c52894c5d505ee095c05682388ff7205440b87faa24f02e407251258e120c52891c6fb0611448628686fd07ea147a88fc197062944762b386930b79443688687030de9446e191851b0a320d32296c7150a59446603d81fe8ee320443b848ef84a2096c477452d8a2a066c29651178ab618fc2e6511581fe10c2889c48b0926260a888c08306f51d9e40f8766a21f1f6c39dc8170e75443633d86790ab5074e0d381d2a217020c1be50a3834e428a882cf97071a3e2a812c2f90e1e0ab418b4dc99b9240c488290249b9337241c7838d1ba9372682f83a71b91442617c8316a20f04d42555105872a0e346dc43c98a3603141e4510381060dfa880d10120620e946ea510187460ea46dc502d9ba241ec1d3902ca1fb14340ca90fd0a3e43fe3ca87df8fc21f7a87ec195061943ee17d868721f3176437a50f78a2e0bec34486f4866b011c19a46c58c8e1b1287ac63101fe09e2879c6210ca6156a878c45901d20432577c2a7054a2bba0d9c565036543be06f80a68cdf010c087466b8cde1b6c33550ed8fe61d32875c691075216f2874c1e9203d439e2a1853d0691439634884570c75438e0cf8033036943862cb85baa1bf067c0da50dd8eaa1fc23f9c80d0fe5436e0f98070a19f00f486750d98cc204b414c47a58f4a20443cd50d78bda100a86ac01b002601aa869c7a510221d22868c02700260cd20d8c035034615c40d850cf81be01aa866c56d0072116419650cb8ade06d2864c661025a1212863c10d0e6b1d3c3fc8734a18b1e944088724a187011419a460f8bba183a860c16b02d20924375829a8233177c12441138cfa130a039c119002a044a038c073002201c285fc5150a5942ee19290ba8c2742e4087460d8c1a1b7430950bd8b2e0e442de50bb8b5e022c1be50b981e203bc0c050b78aea3b6285ac3210aea0cd21e4c5e90791091e17f8246a13f146c2f483cc8f4f06ac84f40098012000c3d347eb8a360f223ddc8110f49001e00380010afe070219bc321066d1d6e408875a8e3b1c743dd47198e321faa3bbc71d0eed1e9e2cb83708ee71e9c40687b88eaf1d5c4098772a167204c3ab43378aee11b419b424385fe090a858c321066942be3ab88130eb91d5640887548ebf20343af50ad81aa1f74855c7ff0e5d42a6093812b0059429e094812500590c5617c8314a14b02b412980d2a147018c0ea430b85e20c2a850c06500ce00b284fc0f30c4e09e284ed09d1ff20e9c7f1509d872a0e3c7f6509b874e401284cc3612011407e0cf81b09edf3dbc2fb85f31ed93dbe7b785fb203d3d4e84c8f530bf63f6a84cc5f70be63d4284ad095212f0f9c1f783db164942568498b4107e2246a849c3e507d20f44491509180b6017c0c0508f808a0ce272fc437088e397a846c1950611) (q (ReplayFast.packedGroup 6 0x1a7e33a869ea46f00dc0d65235812e06140ac52338aee430a8f4c2470492081c0e3855a87fb06641fe91e8a46316942e6522f8db61bac305522d82821a2426140b7816a02dc016522ba30a0c3215ec1330cea0af2914c70d244f100c85f52258c9e048c1455223832e41a61589068a44313b440d5133a2661a8a834c70f2211206e171881a8f0f06243c35027825a12224a2c4cf128903f66e58823204e0e9c83440f981fa03e40c049fb89c6139426689faa43f0104037521d883a120290dc3cd07fd27be27184e509ba27ba8ccc5e9018a0f2a3c2c2bf0f0a1e3a8c0c195230119de33b91988f0f04cc33b84d1057e1e1c0ac51cb830a1bdc04b91caa2331bf40c99118a4331074242520fa41e04ec13a52058bd2481290bc24302ee0a72907d0f5241e09da90ac7150a51484e0c483eb23914846339869ea41f18bc261520d807e01aa905c1250529482607982748eff04b424346d78efe1b5a89bc6f9226d481e8b38248a40b0314124520380d6480600e810ea3ff1c8c3da51fd827606028fdc2ab22121b6c36e91fa8e7f1cfc0ac47878e7a1e1a40dc1330cea206c0ac51f98386091412186eb23f147ee0e1824923f305dc14d51e785ce479a8fbc203228f03148a351f58e3e1d8a8b6c04522d9475617d91d4a3e7010419951f18b0e0d2a8bfc19522fd44168828f748e37082438d51ef861647b60ac91eb8e7a1e52068c0af01a144662e980af2231472e2db91caa3d31c4485f51e7a38e080c18a816702d647123bbc6e5233d1c6e138802c823f1c4c88f411d823e047413687770e3547960fa91c382660b8c8e15125832e44928f1c7c50f6147862c89116a3bf365c6c7838b1b2547761b28f58a3b7080c10e51d9871e3dea32cc6590de9475e1b285d70765475634182d723a718ac37a42398bae08e28e8c7190e95473e02c806a9f1b3e341d283931ee53e367bb838f1f19473633e84f90d8d472e05685d52231472627386f90a3d471e10186d90dba0b640b8919ea25b095c89651c5a33e1b9416c51c38cea0afa8e0c577067146f637d91bca37f1c4c30851bd861646ee34f91b98fd21e3a8dbc1c3053605dc08c51b5808a0cca8d1c15f234546ce3a987a2a3631d9c39644ab8cee0d9425545b1840e16c28d7c0b3076946b634484c6a357171c2ad51a9814a028c01651a7898e131420e85088c9b0fd412f917e8ba31dc43a2826d0c9a17443a351a58c9a09b28bec5d322f9468e185918501a146762ea82552339468605c919f8406091a8ced1891006180240dc69f0e7f1cfc40d519b826e19dc15f5199826e12aa8cbc2130441465602b81d2a26f44dc28f51938aea0cc28c8d1850615463e2c5834aa31b19cc25546cba1da16f2302c1410d1213122ffc6050d9617fa8c5c1890a3d46260c391878dfe0c2a8c2c7310f29460e05c8246a3031c04185514d817245328bfc701061643fe87f851ea2fb02bc1d946038ff2180a8bdc3991b1d200e3cb8802a2f306642945177833242fa8b2d12300d9200628f87df100145362ef8246a28f17a4123511781a6445c30151418e3a1e7a89cc673095144de34f91338fd21f6a397c72f22410c5e17c8316a247014c02a8180a15b0fd485691208fcb05943f2511981a2180488bc7331005441e05780d2a203177430850fd9d1615b474b50f98bbe09123c4c7890fc543c607f863104f5045e008801d022d43ae34e85670d3d43a62b99116a1cb0bfc8a050cb834e453281cd163207143062b390e4a14b159c875508d85e243f2816d101205923be28a9164881b143c2064823872a44e2410c3a7226d207e33d90f884770bdc11d481d85fe451a40bc25d11dd2056178912290270c6489948118b3a4462406c50f220d201e0b690c08fff00dc86547fd8ade437a0d9c19f03651f8601c90f08d8b1c0c36247d78aca43a20d6c19f03590c36178830c84730bdc11c41fd834607f20ffc1a303fd0dd618e83748f8f0644852451f8a1a147a145c2f5051506fe0d081be838306840e04371863a0dc2144c2f5051108f617b823c846f0bdc11b41af833e06ba137c1a504dd1e66178908c86130bc4184430785e20c1a182c2f106090cb618c832c882f0c7c20b4413863e104a20dc31f0835105618f84148957143c25543b38a260eca391c7990e451e5e3cc87968f131e643c4477f8f321dfa399c7990e6505963f081648e7b1f8439e47b38fc21eca3c5c7e10f8d1cc63f08730801f1e2c00747538f161d4a395c78b0e551c7e3eb871e8fa71f5c3e947298fae1ca23dec7d70f7901463ff80508ff31ffc3fe47e9902e20523e2c8170f891eb640b87ac8f0b205c3c24747903e1d1a390c81f0e411f0e40f87c28f5f207c3d74783903e1e0a3f3c7f9100d1f463fc87d08f831fe43e047cf901a1f3a3b7c80d0edd1c9e40687268f03204c3c0476d90261db23a2c8110e891c5e40887168f6f20443db46d790461b5a3f2c8210dad1d1e40e86d68a771f9c29d47458fca14ea3a1c7e90a7505963a281648e831d0c0b247238e8e0592390c74102c901463918050801f1c84007471f8e3e003a38dc71b001d1c5e38b800e836b067c2b381b4857b0bcc15e42bf85e60afa254c50f09510ec628983b0876b144c1da436f863a0dba1b9c31d06e50db618e836c88330c7c20c4e5f889e397a8b6c32122d945ae28b916aa2b3) (ReplayFast.packedGroup 6 0x4a1260cc32d0f4630363a990de97f3037c63d41f98ae200ec18c81f8974b03b45d241f9a1be07e43a44baf85f60be435e82ec974b187c20c4075846209f403a8ca3170200ec2b88af10ea21e845d28cb9175e204c1c68d3b19552ebe2278bc2974b00ec2b88c7f17862bc43a483192566311c0fc844308aa11646588cb317ea32ea5c6c6b90ae6192a0fcca5103420bec17e82ff151e2a7452c826b03f12bc6528901f03b6317203ac23104fa2ebc5c18b7f16de00ec2b890df0e921d4c03a4a6f856e2e345bc80e906320bf417f82f902a20b8c16f8b9b17f22e9435c8af114de09ac0de4bf9871a165c2de41bd94a2068417d82ff037901d6074831916f62fe403a82b70e862de203ac31914a2068417d82ff14a606ec38b807525491d0e52881a105f60bfc17c826b05be29540dec1bd03761d0c38b859500ea084a5fcc44f13752ebe118827d175e2f1c13e8c8114a20bec17f8bf918920adc95a8a5297f303a401b928d25664a546618ce10b2a14fc2a78c5f063a15ac86f87490e9a1d4c3b887f317f21a342dc8bfd8bea336a5fcca5103420bfc3258ce70c321a4c3a1826d037a297a5ddc22917752f762b8803b251a4acc5e98be921be0e343a887a106592ebe5d782fb05f22a7455582df13752ebe5d7844f17812ebe5d7844f17b92fd62b98c3e97bb15c401d8bb7251a4acc94a8bd317d2165429f854f071a437c3a687f3223a16f461e8bee975f0adc17d832b153108c65ff835f182d08be52882ef045e08c43f24b7b85f60bf417c8a8715120b7c4d84b73837e14dc136427d96f62f7413e8b7294c30bec17f82f914c60b84530427d84fa0bec17e82f904ea482413b80e7004618542a7862717ea0bb460e8c0d17fe2ebc3468443043630645fc88090c692fe622187bd0f42106486684a1071a440c6024bf585f6153c17f821317ea29445fe925d04522fe292ec2fb05fe0be45298a5505be269a6a7c75503812f765bd8bdd0ada2ffa5eecb7b05f60bf492e8c1c96f709a45bd85710ade4a425bdcbdd2502353c96092bf17ba4a045b7827d172e00ec9648a5103b62dea940c2fb05fa316413a527f892a105a69dd28d043d31ee01e927298b3005401180a697bb4b0401d92bf04fa294462c81dd18f62f749408bef0882185c6144c7b94a231640ee92c10076407c3a787e71a764aec2278a510076077480f87510e9a1dbc3d0832d14a2077493f80c914a2153c31392951a6631ec62a83e70452099295dc45924fe185431c4d3b94a200ec0ee901f0ea21cdc13e8b9701d6110c9564c59a58200ec95f92bb04fa316469d8b9716de4b246a7d281175534ee963803b04fa4a0469d8d4f25934b0c80f52c781be0d6c5ec4c5994a2076c0ec82fd05f20acc62c52c1a57e09f45288ccf178e00dc96092c3203e4b160ed8c5ea587185c2228c24a58309a494852bf85f60bf490441f9837a07e43a252bd8452098a94ac2fb05fe4a5295dc35f257534ce06f8d32a57709f4667831f170629442bf81df04d2068417d82fd05fe09d490482772522039c0118bc70c2a153c01b8445042606cc62487490f6e1d1420c85990b3a1284670927519854ae61db8402a56f312495ac22918bd4ace17d82ff0b4a4a52852c59921494ac62518372a55f06bc876d0ed0b7542f604f84db21794ab6098810a971b2de49468b8ca557095c2dd52a984ae097c4ac52a78c4a450a952c2fb05fe4a82951c07700f231249468cc2a543089410e85a50425024e0498716a4f349e42b2856317fd49e666d8571182d2946929927914a14a7e2a385cca53b1c642c9529b8b46442a94cc79f0c32496a94bc4ad085149169228a10a5230bec17e8ce724ba320293cd29124f2336a94ac081042549e693c8cfb86a233ea949c07701354a4693c835f06b232f2947c38d21c14a3617d82ff251716bc944c08b0425494e929924ea50f16741b852858e2e1d2480f52838a8e0df2940c2fb05fa497293fc2fb05fa09da86bc3af0192435a93ec4670ccd49ee3de8750a4f30bf417f92778b16018c0eb52758b46440a939c06b24e3006c053526f80f21d44394809ea4db0edc85d526b895a440a934c0590695499e03c809ea4cb114431c508f8aee119c847427d85f60bf407f863104f92fc62d185cc8e4f1c9c04d4a5194a22fc2931c55f24c317d42dd525f9566094c52e525d8c4e09da92cc2df154949560118114987b1a3432547278e4e1d32614cc25203d294661e8a5106be30a261fc6250d72192a610c9b513660b844e24a51a4aa10cc0208a5121612ed63a587190e9a1fcc2b285f524b129465288c3d0aca2ed461081d90aee30fc30c8c25035d496e3f38638a4b316ec92bc5350b25495619892538dc21bbc2bb8666a4931b84377866c986f187c0768416976b29440ec82fb05fa09dc87a92090c4e30dc5da8c3f088a00dc2b7901f0e9e1f9c9245251a1be309631c8c1f8fce1d3a528c2fd184a0be45448a1105fe307c528524f808242c2612c2fd05f20acc612524d8aee0cc2925c6190c71492617d82fd04ee18543138639187d491e312914e984b0be46129245a48a0a841528962a48b25241518a14a4870bf417c82b2a4831b843778666a47f191c1764c1f849a307a91ec2fd05fe48ee02b81ce8e8f0bcc33a8746a36746cc80f52398352069c12251d38e16182a317c62f23a5))) (q (q (ReplayFast.packedGroup 6 0x1e8c3db8753182214e46378c090cda06c414f81df0f4d31be2328d0f063e10cc28c851b01da105c007847900920d1c6764c118f6e1d6c18f8077034608046588c8b01da187c20b800f0e8a11e4024857b223633b23b2c59d1822334c25187410f561ea43b2871d174a320c1008cb0982316741c98563006a0cb43cd87a30f761d4c3a08c110fae31ba658c627193f03cc13d4201856a0802625c35f189530d6232846d0a2a146428b8c351956334c6638cd90946208c64f4cab86be3212653c37300f242f264fcb331676124c4c34c35990a085c23684650a2e0d7c6698cc719b2329c2518153137d1e9e61a8c9f19160a343d341bf8ae206fa64cc0130046043a64bc6b90a09321664b8c8519bd325e6288c938aee493a648cbe10611323606f84009913016488d4c85931e0d4467f4c7f957e26dc2688abc89ff1ae428a851708d613fa62ec38f0659315e2a7843098ab145c28d808b0b5e0e02629c62704f5263e28c851b1781262e1e983df131526064c083eb131d314636f8c478dda199a61fd1b90d352e2e28c8517171530f601d91b30659265e1d2832c932b191c0394941928230f44ca84e7132d30f626884db133508e60598238984b145428b8500983b15d49274bef861a180e301879297d346e434e4bdd81ea10c23f6c7e70fd92f4e28c851717a52f66312914897a703d42154b8b864e44525bbcb8b22a22dda5e6c5170a362f0e2d18378978301641a34bbb89da0fb404b81850dee0b9412f91a323dd2ede344814105b12eae7c691de9737356c703838f1c05187630e867504dd2e5e0d381f2928b018c8c74941928225144a14b8188c20cc25bfc70b0cd92dee2b0926496f3013c0e04b738ade49423a0c07907264ac2028c0510e812dbe86390e296db167403b83730f561d94395875303fe026c127901e95e3102c26484bf09460e4c5954aa589462caa547c14d218e437a537c5a306f926ce2d7837e90fb474480f47e18b2e0e541b887e121ae16ea3f0c079072a026a3bad0c904f10dc603c859706e117460cf85d08ec71d3c3f392648ebf1ef43b147578c2e49923a1c28d03a91a3e1fc834886e30e541b845d1a4f61ffa140c661204d07f629f853d076e0d240fcc01b06f906fe01d90de837b1d5c86f414b8ae200ec80f414783b6407a058c4ad229d01d6118827d00ea10cc0de803b0ae206fc058814716fe2dbc5c080e921be1d243a8874d0ea61dc439b87f3021a05445378b9b04de117430f8b96828f0d7c1ad8bf91a5502c62b8803b086607e40588c9921be1d443a787370fce051c63f843302960b8c31e414b98fe10cc17c814b136907de24e8ab082970b8431e414798fe2f0421982fb05f22a5c0a389b317820bec0828960828f0434172863c816315c401d83190866294417d82ef05fe0be40fb8bef19762db407490df0e921d443a987370f42043419681510296051c5bd8d49050a07f454b8a5305ca307455280b109fa1c8c55087e307ca08be380851e83fb2dec15b874318a907de52882fb05fe07dc5e18bdd176e0adc5dd8a5283ef18642b8803b03ee309457841f781d218642b8803b03ee437a0fcc57100762dfc5b78b81175603a486f861903ef1d243a8874f0ee21cdc3f3826f0fc20b8c31d41bf846206f403a843304fa07dc5bf81f9037e2eaa0fbc231037a01d413e821b042a15c401d8319086629440d081790dde06fc0fb8bc1176e2fa45f785990c32437c3a487510e8a1e842bd8581065a2f341cc838d17b22f4c04183b706f648641a241f7837e15c401d843303ee07e46a990df0ea21e841968399187d07e62b8803b187a437a0fbc571007610cc52881a1192e32643ff92c30ea232443d0832d07460e641c68c93191a32242569111076e0d4464241bf85f60be491f41bd80ea10cc118827d14a20bec17c8c8117062f1c0de8285050e06fc0fb821b19c207e491f8ce683f300dc13e8c8101d22e0c10a8c4921be1d4439b810d0216060c3a6876f0e9e1f9c3a487710b320b745b48a5103420bbc17f82f90c3209bc31d90c105720aec347828102b2317c117887d0e72076c2e8826283ef15ac10d8ce0837f32045288bc7037a03a401b8ca3037e437c29885330ad633849598c49056e48dc13781b90eea1d7c0fe41bf994632045e380e9006e10cc3a487510e9e1edc39b87e7021a042c0a88cd5037e339c2b7924a837f03a4219845d199e187c93f41bd94a24b140748037151e339c0de8ca3035a03a421987490ea21dc439b826d021a187c0a88ccf08ba33520dec03701d229440fc81be80eb01d40de81f6951f15bc30c901f04da1d5e3b88748837f2a3c3a4901f0a6614bc1368757037d2a3e3aa877116e507e610a92b683ef2e0c17f81f714b2085462492b514a107de5e384510896339c5d78cd4837b01d4118827d03f22dbc227827d16fe07dc5bc80e90ae200ec18c8a5105f60bf417f8a8f153a296413581b9203e1d243a981bc83ef03a422781f697c31c843c641f794a20bec17e82ff151e2a740fb8a5883f307e422381f9089e2f845d7844d17dd31160c391ee83f307e410a8c450ae200ec10d90df18a61d443a787a10fce0cb41d18c5124962ebc62a41f983f2315c52882ff0452296261fcd3318f50a06136826f05020ae40ac91eb102930f630c8c2483ef07dc60ec57100760c640d081b90376) (ReplayFast.packedGroup 6 0x16dc8999212977301841a34b778b060d225b5c05d03010fc684983f112320f7459243f187e20f644894b6796ce0fc41f783e512352d9e5b3893307ce24625b3c3f307d22d020e4c1c905352b262bf81c0954b05d40b98a438c5e09ea424c51b01760602423c8471092156a467c187032206344674a418f9e1ee24dec9b5155604244b148af85be27023d3c2df13791d9605787950e62034a3b1c2eb22491d0e2f0855a8ddb1c048464615815e0f8c2e983b48b1f066c90a450b811212d41bf450180763062253c6dd0dca1b02236c7030ccd103e28b91fc870304d40c4815886d7189421841bd80ae01aa0bdc25d01a503ce1ac80f282170f5452040f3931e03cc6548c03021633c40bd85470a7a145c28d81bd0192037c5bb8c65001e00c45ee87510e5214041bc924f042e33b46608c4d071e4a4a0dec98f021633c428a851b080103ce4c78c03021633c428a851b01e632345bb410b931e1b7c1e786f10c2231942fd85150a362b341ec8ae881e703cc0bd85490aca003c0858037151e10cc5ec843b17a5042e28c851701ce03ac2188bd281e705ec2a5840f0216263c079410b8a32145c30b861917a644542c740f39806067c6178057081e15840bd854d0a9615242a3810b037a11b400787a70eca2ddc01f836b07022f4c676831f0e8a16746268081005a03cc3a1858e88db300c20780370ac231940f48763203d06f62b0880524ca20143a4856102f614f43d38765007e407c01d8cc10c7210cc19c417b82f606f42c74367807a0204877428381d610ec956417b991230bc02b846d02161bc40bf817b0a161bb40d28269094e2f4414c81d503ae076460182470aca3154676831d0c2a103c45780e9006e407c3a487510ee21cdc3948a4317a6187c3a2826d04de1d0c1418b7700f21c5c1b3809f013604cc0a480ab00a11d0e0d2874294872f6421992ac915f300c2b281d9034a042c00787a716ee2b245e9861f0e873154676831d035e1d243a285970432340a30ac6df0dda18cc33444a7991230bc5e28c030e8630bc0f880570a32145c2b2803718ca07a480f87490ee2129c30a861f17a610c400a806e8ef3293c1ec8a428ecb07a46324743985e1d943d341bd954a32240de458f8a32146c5f244a784fe0a3464380e904d911b628c851b16d645445b343698a5e14dc2c78c28867f307c80f41bd985e07c402b8742821715fc2be810b115e103a085c57d0afe042c5e98bd908c2129a085c33f154a15f42bf852f0a6e15ec28a8519094e042c5dc81bd0f4e11b456a849315a106f60758037131e30bc5e2827f051a321c0de826c8217129c19f8aa50afa15fc29b857b131e30bc5e281f100ae1d0c13f8c87177203b413687790e6e0da401b810a894f0d7c253433f8afa15fc219833f081e2f645f68bd3086e129a19fc57d0afe10e4224845117a60cfc5df87a697db10cc2be857f17b22f4c21d8435001e0cfc8478b7697cb321c8a88c2297a7146428d8c3922a233d25e8c5190a3632748a88c2696ef146428d8b76978b07c48a54bb98a32146c5dc4b6d834608a44084aa58dbe1bb4336443d887a0e2c5524ac988ca2f4a1b4c3370f4d0d9e28b851b06d20d9c56447ed8aea430a3d3c7a719090e0628b851b01060e02281c6390fda164a280c6f10dbe145428d860b07fd13fe0c990ac801f003c5e6800f18aa023c110400f990a145428b800f16da2f440cf8565006613fc5e28bdd0a0211a41af8cc70a0633925e2c00f16da2f4427f8033190a15940cf8c6918f2438c281c3950b2e2efc281843308d211ac5e24bdf81e6043a5eec0330fad2f5e1ff8ccc89ff1b7c37684ff0ccd2f46642898f06b2300a5e5c3ff1a152f1618e87490ea21e8462e8cd319d6129c30b87448a07145428b874d0fe616f43468502977f117c5e94bb98afe15f45f9915118052ece2338c2496db003c36f85150dda145c6558bcb24fa1402457c6df0dda18cc33347a786b2263c5e8479da3fe0eca253c5190a3615fc2be8c2d22a23302252c4a7094a1f923b2c03f03e2104602b806e881f146428d8c4122a2341a1b5c5190a2e2f72007c00f18a10cfe28c851b0afe15f461d915119f1003e0078765066e2db43ce8cd9071e00d4642856317b234e403c831d0a32145c28d8af116522cac58f88af065a103c208836b0f361c5c3a28049067e1e9a578cbd9086e34e23cecb6d15e2111c3ce42018a2a145c26a82008f3b0e4c3ce4af187262f6437385150a2e334c2518af1167613844ee4b6d97b2343c68a8cc7087a0e943cec5150a2e2cac59684d113b11d965ec851717ca2f5c5ef84a30eca10d44f5476597ae2f945ec8bdf09460e4c3738af10a2a145c100c4e11675003e6428433001e2f945eb820117da1d942308bcb0ac600d44cb87a30ea62efc3eb8bb28ecb2f941c9851717be128c5d985650eca2f140a989dc8ecb00cc10b8bb916da2efa100c079072610cc642855f0b2e08045ef8461179600d4196879b0f461e743dd872b0fe6329a100c597072632143a087bb0fe2165c2af9261177d003e642843308da119461a8c4b00ee068c3b28d391a2a336418f859d0ac600d41c7832d0f361e8c3ad87b7040232c464a80ed0c3e105c007874508f201243d3c57b223633e23b2cc85086611b42328c35189601dc0d186df0dda1d946878cc70ac600d41d2832d0f36)) (q (ReplayFast.packedGroup 6 0x28c24aac955128f252c12a89468d9f1b3c9685187891e292a8b5c94d14560a8c5134a37947a0f7c51b4803a30e1b3e40186ce9d5b01ec9434eab9d560e3c7564a49a2d629ba516c1a9043d282e5058a2d04aa292251cc56d1db521c651c8493129920e641c8871092621ca973c5690ac63b62972c5650ad615c482041d38b0a074a762ced1071a3b1287ed0fd0ade15c47be463b8c3218ea971cf7d08a2380a021c04308be203a21ece071c1a380c21e8e0a9637185c31d495984a22562535cb1b04a229aa970ca4f04aa2832622c2df18894b7e27e852a81ff18c407f4f719ee23e141a88f789ee30d641af8f70a59b0e1c1cc8f72a1834b3486046038dfe180c8c452dd89a22caa622c13318894b6e1ea84aaa5b342341ae83571fc143068ef90c0a5af1bcc37892d581f210aa969c6eb0b06432c8e452d18dfe0c32367c6ff0c010afe36782bea59f08140518220a59b477c0c6818712854b2e047821c895319cc09a84db09514996372813924ca0b6a964c0df22ed4b1e1938019064200ac962c10f08dd4b063d687da8f132fcc3c491c2a57f486428251e38276478a95dc6b90a51372e2d383b906f1208e27d86c081fb372c07e882307520e9481552b78c4a131a95ac49b15554ace0d4821ca3cb1e0c8f252b18b6e1a7a4adc1690a5123664bd895b11b14abe558825314b54ab601e80a6a553020410f5295831a060c47052918b3e173292fc1f300ae29a28b9c5cb0ab544be3f4869880bf1bcc378805f22e6075a337cc590cdd237612a88dc81ff03fc2174b1789f21b02540c257135129a601e806a92670bac897490f92160b9446f48f391e623b2486d25f04be095c52a48f39212095447d48f1921e243447848db91b623ca487c93304ae094c58b48db91b6097c487493394d2097c54048f391e624ca486c90d04aa24b24adc25312b5236e58d82531509234646d92a911aa0954468490f84ae29aa46dc97d11b6094c4ae48f391e609544875285802e00940535271802249c211ec0b304794a061c583a51b9949fe35c9178a4fb15cc2e652658de61bc407b8cf4a4c308240464ca7827a329a92ec2dd044949460cc80bb07f20392923c6ff061148fe14c81f1053948f604391d0963b06ac07d90a095ef274457b82e31639485e2688b02a42b0484144521384aa29f2904c583069947f680d85f52031390e1c78e42a3c7478c26351fb8b6e44da206caad152e2abc2068aaaa3df189c13c51e981760f1a8c7d18f156527564e585b713a9478e26284250a11017e02f914ea3bf06540c4818f1271475e37986f10c2547462d48212a39745e41ff51c98b060d12457c8af154143064bd818313a12c3631390c0961706a41104afd961a2c2c1ef83eb15f946ce57682e51385468e27684db167546764d382e514bd463e4e182df1545453e37986e50de21b748a7515d8b4e0df28a8c07f00fa060202ec05d0691453e2c481d6a1834304239514982e20b6a877c16921dd44ce27184cf157929961ef8a64a23b0154097511b8352069c0d59216a2331aec3255115803e0d2287fc299052e04a40e950ef82ee039286bc1a703560a5a869d0f121911d0e2f28742985b4054616900aa19b066c83450cb890a12040958348a18f0c9c1918480a18306ac19386310ab542f615591fb215f070c40350ad807a01ba84ec1a9034e30d269dc4871a76120209bc13723c612aa849c109134d42367fd8ff106a63f927c6cf8d1d9e076c78950278eda1d2a7c6c1e903c639ca667c6dd0dd6333a063c023003a031a783c12d053936b684081e91da536964e1810915ad354e8ae851e9a9f070c0f946d785ea193c36b92249a93059c2614d3b824e10ba699c70121fe1e62687c4f909892d5e2498b569a0f00ec1964b0b87b62c2a681c2cb030133fe1fc917699eb03ec0c04cf1a13a36a46d1838d1b4933b61c6881299d7050409c842e99cf08a478a429b825a0a6a66fcd4f0e91335600e806a988331043a44b798b022de263cc0fb18f1334e0c382e51029333e324866699771f143c7473f826a1cfc9084cb983321b742944cb3a1a60dca658c037203d32a61a480c10485329e09c90a083c307b40f08e78993b43c414e4c8b808201aa644c955149212645274c8782820b6a641c06303a52c3658683d91635312e05e8c4a98f30b0c13d4c6f8bea40c2634c6dd0dd619b2632c013003601ba62ec05700aa0a7262ac8ef00e5070685781c098a331542fb8c5098ab3b642fd8ed098a317d47674c4d86a23b02625c081048531063ad88109877065c8844c3981f210c2050c6dd0dd6199a04ec3b92175000e0508003013930d605c8242985f36b41c68daa985b0e3c6d94c2980b20d2204fc10d001a027a3b2c3f30ec9309e2b592ae96df00cc5b74c25a27e47a21b4c03b06d12a3e0198a8e976b07a45da4c2387c6446260fc3ed2395306637f919c982348f48654aa581f62a92280c5710a010e062688380981300cc80f4c03806a31724cbc035132d12ae05991d6826f04dc255464d832619325fac45d17e9072609481c8840313ac1004b818aee2e0215ec2e305792fce0c491c891df1c1c477482186322082408c1a310211ffe0cf87fe8f331c043cc4bed88ca491a5f2c16702e203925ecc57d0afe3c1a5e9c0770b3207fa5e8c4ad06fd1dfe330877e978b080c5db4bbf8dfa) (ReplayFast.packedGroup 6 0x20864ec8b3109ce2cb2007cc15001e263c67c400f990a003c28a851b06ae0ffc694400f801e32ac66c80452169003e63985170a36208466c800f1a2a0de438fc53f249d003e00785651909003e5cf80790066067c80f8751131e33e418d800f17161c7c02780f290432e7c0198571203e1d443d08af11806208468a4af1886611345788d4a904320845e68d46867f15bc19f8b1a971703ac0748b8a98e732140f48c72971732545c58d38a16b1bc436f90b50c154c661f59318888b03ac22284198c2e10629b0c4010ab2100a9afc077038114be09d810083834d7c298852f038207fa9afd01f19be1d2429a875b03fd337e66f901ea6bb12f425b846ea6b7320c0628062a6b305a488453578caa12029aac6490c82156a9a9c2ff0bce1bd29a2d1570c214cae233924c8a4b1c1c27c8524827f04fc9a25325807a4caa520ca41264a493a9a8c54f0c954d3e0cb8310a69b06642934735a46e00dc0748734a69714444ed53498a1248b29a3c1410d120b5a999c3250ae64cca310c6230c4a18840bc8484a64b4c942bb8a40a68b04ec016533588924cd2992d325249e29028ddd1bb061147ae8f583089dc73b8c2ad53438caa1212982c70726094d063869176a35b05048d646818d021a142ad533f81760f2a99ec04706714cee044837ea4ab004c92a53398892335a99bc70d0a494cd62288be2a667168c2ad47bda4f64cb22cec7bd101101ee289850f00f616741ba5325a64a29042ba933306c2353263bcbdd18ed4cce2ae853d06c20d5467e92690a1e14341e791f3266634f422d841d1a860e743488b3b167e1c1c29253338866185c99687b7100a18e2990c36d26424ca2998c70b26054cbe386930286df144c287836e8163117c05853298a1e1434994532d8a1e144430b841294830d6c1b08cdc89df0374424443f8a1e144430b843f09de290420944ef8a1e1434348843f09dd4cae041802ca2a3454406e8a68a283143c28884410c2e450440953298d2213ba8a0d14108254c9e03e80830fd50db6289850f0b2e0db21b7c07906dd4c961b08d5089e3053c27844158a1e14440758414a6470dbc990c7bb0f954c7e07a802ca63b11a497b426d8c3e09b2384c7090625051e2b88146a637139c172864ca6331bf428f4d33832a34ca98bd28b0fd54c5631f86450e854c4e17e86570de946ae2e091aaa623177c97549b3811626ca987c3fb01720464031c0632621424632a86688e2742440eb4559862e0ac438985df062e44ac8b88217048a171c2e0930f24721562988c58b0691156615685592612199a316c62f04ed18a631686290de94c3e17c87130a2a177c311912b062e45c435d85730c96198c2c786f509ee16848f3868aa61b02f4123426397ba07a43a6876f04c5188e31186210de94c2e88186870b5e0b62984c6530ca2156a983c5df0b92474a8b9c5c322e5034e0c880d2993b198464e530589fa1492981c6550ccd48ae0c8825901a748ac069530184be4b4297fc3f70bba1c443084c3b8e1e30ea97ec64708d94bee38186c09dc700941bf4e6b8c7e11b2519c47d00c20d2a230c4610671243632a848691d7239450788eb04a628ca0eecee303ba07ac0f28e6a91e7161c37a48e7921a23ca472c8e704be095447248e7940a095c47351c9928a09242f491c8a3231c342945115a47200b48b3805704913bee0ed81e71df5092e0d3824a86d711d41b5846e9f430644185476583221bfc3b2830a819b06448c880cc9ec3153488a405d8a92017222ac4551eee3e8422c8e0c80db01b4029805907953b8e7b08ee31d114be67cd8f790886383a97bc04706654bd62d58378a5e71b9436c860aa1a7434c86c4c9d825a1dfc8648c8319394bc636c86e30ccd3dae7b78f6aa5df1b8c353846c81e703cc64252ed8e1a42fa975c70b0c214a1e02084109f5f165c93149a582be0eca4cec99d134a09544d04dc981d603a47d74a3586463722514c9a1146a0b8c5144af7915e2bda120c24103a529961288a649003200494345ff8b2217fa7c7cf791b320e3c7c752d99fca0d7c7fd508da11a4b647f5834f1fe5307e12b8c1ea5cf15c497352df8e0e4b7a94ac18b2529343e33e8d0ea35f175c8d752e98ad6302214dc6610535320e2c58c82894b143c252479d8a261e728f0c3f323c10476090811c83bb3bac0ee8e92877b0ef45bb4ee383be3b8a971c25b04aa281a6e4c5830ab536166e48d8507320e841c38db68a570664295509781be1832815c015003a01ba776c1df1dd912c62588142a0434b8c226844f1c251d6606f822483df07bc3ac87909b9f169c1bc4d859b0a0e241cd902a9b0b36fc1c18dce96832d048108359205d2d061af835120952a167c68a8487b32d0484b8d8507b22c9a970c017003e01ba8b1c05916ed40e61a8835f06b6412a730d03922c6113c21b8e6094d729ac5ad4b41a12e36145a04f0187ce293a53bc24d14ed3aae1a7835d201d361684b83e507a22d4a1e0c583078230a20e9c05703a535d60b784c296af13642728b58946f3aac6ba47799e023ae40ef903a88af36640ef8d8482171de451b83eb0215115622a8e1308a6380a22ac45708aa3df253fc24d04b629fa542ce911f2a077c7744a79849a29e20e8c58503a129ae53589911327122c4c94a6b89322d5a400ca6b049a096c54246018dfa20043005287a5c2)))) (q (q (ReplayFast.packedGroup 6 0x7fa51cca391bbe28e47368dd29c2b0e6470a4e6d94720e646de4aa5886610dc2278ed51bde03d45524e179c2e078c0f48e7a9c2f3b640ed8f1c9c2b0e1c8144dc18cae0a72589cb1303c6076c76a8ed717ea3b6a589cb1303d23c6478d8bf51e3d2c4e73e8e7517ea39da53fca7f14ce09445894dbf8e164d126a5c4ad08e5351e8f185049a7301e404d4b6f96de39bc0f18eba96df07a40ed8f0294db29b40f481db1e1929b676481e31ce124462a78b6e91eb078c6c04817902e23d4127824d122123d647a825914d934a67fd83831fed345667c8e6d03c63aa267cc1e91df533d6954822499c3172410f4cdb8d7249f266cd0f51e9d330e2ee9208997b1c3432a866c995702e412447fb92c61fec0fb4ca387d613943004c9988da4c54322910c992b4ad44b147fb8e1a33fa34cc49d12c517f634c87fb0bf932463308f06978f1a1c16d4b6f840e439218fc45d1921024e04983a71e9a3254778831f16de2f7474c4b6f863e0e9c1d080931f5a0e547d587490eb62f1c794926d16dd325618f8395074e024c7d583a11f5a14ec5b7c3591f5115f62d584b306fd14ee1db8062865f26cc8a3837a863f0e9c0498fb0834712cc97a40938752024c0d191f31c3611a47eb41a386b2024c1d083950752068c18f81031f964c7470c431f9c2a4c747dc41a39f864c7470b410383fa0edc858801100264a0c1a4409387520e541d091f30126004c0d18103086600c48588577065e0c7c0fe8fd119563a7a18fc433063e32ac74d432f80623362081d0b10206116c7db8fc903fa3f02081c1031f95068e0d18b6f23e60cbc22d843300620d646558fd283472dbc2b391f3065e116c18d809308660e547508e9d01d6185c23c808b082e39fc38e81a30b3214ec2be8ea296df47cc197846706b23f7238fc57721610cbe1d483591fad0c7e7dc84671f79024e38f924f07420e542bb80931f8e3f447ee81fd1985024e8f983a1072a0ea40498c95063e116c7eb835902050c7e7e08fd303fa328a081cfc303fa3ee2049c32123e60cbc2a28103005a012421983a1072a024c74e8e9f03fa32f2049c0eb063e00c40cf87ff16de024c3a44103a3e615dc29e843300620e541d48c9902063f0466cce9d1f8e32ae30b8b7282070074073810306fe12842978127069632f46558cc99fba330e1ac8fbc997b3a8c1ac8e9a99571ffc3a487b708323f4c651c3591f6d326622d842506fe3f0a64acfcb1f7e2f447e44c918c4a3206256842e98e74614067481b89da206c61385b30e72479410f4c5f85be4622624c2a304aa1b3a613c13305c6056239fc4db0e7d305629f935097ff004c01e919697fb097c4804bc784522f4a4cbc453132d2e7e2568bec971703cc31146598a3219625c1c43300e611524c5c5410b99056e23a8bd108e5035601f931e819f033c0ad80d4930326044cc898907aa26324c0c98b13011e1616f918902661e125b4c2eb0e112bd637b92b095e3065c8124a778a7a15243254a61855a195c336484194c2378c6e083991bad20fe420883f005909b61cf839d1b7d03b6076826c94c715940d74a6194c20e6c1d3908294c3410c1d09032947328e41cd83a720fd28e682083a1205d280e2d1837e93ab402480383572005271e371848891cb23945158a6304a22c1a472d2e314ee28fa3cec39915e11d762b18a388bf3154c2a285cc8b7b15442a185cc8b3714f41a5424b8352092a18ec77f19060a6a177c2ff0e22177c37a427d8e160abc33641fb85fa049467a81bb8cae0a62065d1570c15001e62f80cb1716001c67086f30dc20bfc66d860b0bea2972065cbff18be032c5c181bb05fe0bec9458cc3000e33841ca859717fa06820ddcc5f14a2076c5ff41a18ad643b497440cb800e338417f82fb2516330c2cb821519462ffc0d080cb18be29440ed800719c215ac0d7874d0fe60bec17c8c270b7a095434689d505c62bd20d0cc5f14a22ffc0ed82151946001c670856b035e1d343f982ff05f64a2c6618597034229842de41a1800e338417f82fb2516330c065c38706ce3322003c00718be0bec17f80cb1716169410c821317062ffc019802314a2076c0d687490ea21ca413e8c8119320bfc17d8b8b2516330c03c831d14a2068417e82f9178e053407480990e2e094c0dd89c681972ffc00382fb05fe032c624928b0b4a08646618213170601e40fd427d85f60bf413a41fb9706317c17d82ff14a629440ed8033035a07ec06490d483f71d343b787510e52098416f809881970b7417d82ff03ea0874047827d19020adc529400798be328c10b8b8b189229440db8b6905de336c0f1800704362e0c5ff81f3254600cc5ee829f182a1d243a8874d009e0134025875b0e521dbc65e881103f6330c2cd85c90196098413280990bf2061c0998c908197032406592b91991166e17d82f905d9001e6518b9f18be294466d81e31946085c5c58c490b36330c408875d0eb642cc3a48bff000e1f5a2cdd2a3011e317c5288cdb03c615fc17d817d05de05b417f82f906c64a346248b8b140628145ff927900661f5c9af87490ea21d2c027804d00961d6c3948719197a07fc2cd88e50192039404c83cf076e061c099879d141123964728592982b31245288b8b03b607025cfc21b17052e2e528822918912bc6194902d07360e5c6ee4aa5807e0452167c2cf1549) (q (ReplayFast.packedGroup 6 0x212c4218825067a0d9404b8dc2804f1c3442284fd09ee16f4010849510a220dc42a884b0b6e30f41b2884316da33fc41d8c1f104900860158021004e006424a883e8aa3293c445454ba35a14122a1c8bd0aaa150c2a8854b0936211a422c495091a211261ec323064a0c9c8328479208d213624a884c9867175412a83eb0c0105d60ba86f4940b195c14b47ad8ae230f21b9ca0506e512ae387831284fb195c13e41e18dc61b0a0eec1e103b904de2668136875b12ac1b287b10f5a0eb2618c323064a17741fb83c482f7062c0bd4c0582d641a25f0c0270032029a5bbc1f50f111a7e171869e89ff025c27f4b6d8bd20c8c19280c507992c4e32b8b7e949f19548634a0f818a427a506c53d0a92032a504c3eb0b6e1802502c2e518410dce92c8c2080970dcc02580710e164c3c8ba497f893a25fa1b9c04b00b20dcc2f880b900e1263e33e92fd085d0dce038837300c6016485692511442252624e89488ff70e3c80945f1a40a2ddc124437380960bfc4c783230be2069c031858b21460dcc64c87fb0be2428c0318059215a012c038914715e223a61018e9a8ff717c44a290a3025a0dcc031807100b242b49288a0513d6012c2f890a306e601c402c90ad00de00fc02087fb00c60c8c0d3935b0b162514096848511d211d49288ae912e2126456b4a058646012c2f881a726b6162c4a290a3025a0dcc24288e908d91fee2f8825b00e2018c8518af10ff527ae95f850891d31894409c5731a0517c602582ff131e01649028b77049205c40b580b922ca01045b784030be1012e02580708e2f0edc53745f186b62a1229cc629085d13764748a4e86e7161c3309268863304f49304149899a139426e89ea828b0264110404b86e63eac29c804b05f21c3c0a481448363139c0c49136828b037c38782f90136263c3b182211e523dba025c04b0a72026c1b98fab01be01641de898f036201bc90f803f0be2088410e83190dea3ca435581448be30164037803f243e0dcc0a4831991ca01d41c7800683630dcc18c404b809630ec29c804b01360dcc4aa849d10020146386866c809701644098b131f56037c0258dcd16263eac06f8059243e0d7c6db404b8a72012c02883731f56037c02c8c65243e06c40a4870f06331c344aa81c1893a20020d8c2fb000e30149508bdd042e34741d38bb4829331940d4809b06e63eac06f80e300b20ef44c786f50b5a02641098225062a0b4478d814592aa127440083f921ce173204dc5870caa49a204cc5ad058e084a028c3731f56037c07180590192320c19d806f2056487c01f809b0e1e409418a80510be22802028c3011dfa37dc7388c311dbe30cc18c81b1033e01dc3a487510e9a1ca43b7809904c205140a4822b05ce09d477980e91292284438b812100a1026e14f8955043a0b740e0809b0be308a402641c1879e283c50285f1031a491c3ca87b3093a07021d8c35f000d07061d88a0d07f2282204dc35f1df901361af8f36809714e41b980c9190601647868ec91a2e346c14f806f243e00fc8148e4f028e15c43a8874d0e521e843b7804b1e7e0134006809b074e41ac10b901306562a3a04dc44f0659013604d8099074e053483582172025012e03b8229038202645078261009a012c0a4814d028a2f849234539990601640f088130a722c4c53641e199f2078468a4b139f5601641db83490a8e2a96632837c902700bc037453999063eac1b9875d0a722dba3aec059243d14e606f88f500f203241c7809b0e561ca43d187510a7206fc02c80df11ea0d7c1c783bd131e305c55288131806385c2ae875d0b4a199433186f50d4a173229cc07901920e3c04d87290ea21c941af875b037e3a145b68e7886e73eac06f80e300b20ef40648c83131e17b41fd870b069a2f041a490e7249e182c2a48fb105f20c0408f90250dea01bc632902b0d5600bc01f8a6f04f20b9c8989331094211dc319864b0866107423784c91ae2285c5898a6d11ea01e404d87250f761edc1b98539082535c67dc8b6f14da0e3c47acd7103b623d26b8cd8703d235c27dcc2670ed61db43db874b1f7e3ee47e0838f06be361a7e0c35f1e193efe7df8fc11d322e9475b4fc1a03e2f742998413206d3efe6de87d71aed3ee60a38fb79f6e0e3c1af8d809f6f0d7c7644fb180b23eac1de83fb01be3ec2688c3a5071e34427d8c059069215243858bc1069a320c4c7902b16fe490c37a82b3192209ec16682c504393eae4c780591f623eac17c870f032e42b418a8be521de21241a68bc106922ddc333853d0a921bd4354864b24320b9c8984fb18e1618447d6c5dd22c53eae9a08c83100223941f28a85093a25527d4cfa9142921a643a886904aa21b27d4ca2304aa2802474c8e904ae28327b7d27d0ccd3ca62cf85a10de93c6e33f832323aa1bd42c391729e0f14f494f4efb8ae618943254ef1a292091a76dc2ed0439340e89f855b0b4a091a149c2931a053b666d289709daf1c0c3364ed58b3e16948c14ebda40a457475e48e391c6094c4d74ebda1760912549ca9312e20a8c5594ea389322d82750c4211d3b049c9a14e9b85da089273fc625085d39f697292e71d7a157c75d4e7b8c7e19142ad4c6f9cf617ec6374e7ba05e17dc8204a618e1e298273bd205217539d67b791fc9cdb39142248e3e869b161c32a834c9bbf08a42cc8ac90016) (ReplayFast.packedGroup 6 0x1b94308417582e605d20d2c5410349211637d8bee86e70c041b94233846621a241eca5117151e761e7879c8c43146431048238cfa208a0a3c03b028d20d601987fc906715b44cb483183224c02177c51505dd20be3288e6a905729045ed4827948231aa3f2ca4119951e665208d2c8f0f290469347659482323a39fca4119411c065208c4e8daf290460546c994822e4a327ca411a5d173e5208d088957290469244a5948234d2202ca4119dd0ed600c82270246459a15cc1891aa506962a48b0c823b069408e42b78a221b5a156c4e3177d0a5e2758b5680bf161402f42959f66024c6ce428581761faa11ac65525f9059642292b302ca0ed438392c88467048c1268251115908ae38391cc82cb0ab44428859035606a41da915902ca0b7c441416583520ed40b2822b0466216c1568ce1112a048c44e8255149e225a119c22b035606a41da91590466217411a82ad113d08d60d581a9076a4564091864f114e095452788a0846706ac0d382331dde0adc15c822b035208d410f84a5076a172442292b30192211c047828510be173c4568159221e4c62142c8a9108e20ba11ac233052e048c12a864f112108ce15b822b094a10140918233046a14341da82f703520ae41428ce1052912960ca81930312217c4238826852b1bf4448422b82ca0adc0d581a9076a456409182f7034e2294432889b02661014422821f108e193c2d988ab119630640c386ff0baa09545208ee504660a120b2c1a902460a540b288ab10ca193c46582550dfe4b2c45981ab03520ed48ac88a5188a132427584d9117e2c744634165852a059415b822b05721012115c1ab03520ed48ac84a482cb0adc09181a702ca08ac1198ee4894b12ac42e4165894a05922e7c85f09ca22a20b2c2950b9e143414a81ab034e048c17b864f145a16cc364824d032a46043ca816502363702364c12310be22b445481890baa094465145cf8246089c436864f10d2173a327c9a507690ade1da82b7224a21122e7c85710ea293c43742b78b9e0ed409181a9056e22ac43282df043e3c842e4825511950ade2e78845076a06a4959821f0b92221404781230c9e0b7c433886104aa0fac06f82b68c9f0ed409185450352005c790825510ce22d43c384e511923ccc35c84fb1e6a230419c844d1e61173e0d581a9076a456442e88a5035606a41da91590957227c0c481ab03520ed48ac8123043e16cc2e488a1114e139461943b5876a224c37d92b3011e12ac42c81870e7e223436488831036221a255c2e510b112960d581a7055e2812202c1230356069c0d48f271e9608a477743e1948232ba1dac2ad11090bc624988c485770ac4255424b8f6646ba091c879034e06a461a812310f22f845b68c990809048e43c82bb0246427441887e507c2326441a412390f2048c84e882a824730f443588790576048c1258287893a20f2125c1a9034e301412141238576143443c8be1034e06a4125812305e21d9491c82430dd6173c054911b050e2262178c8790576092c091825f056f06ac0d48f4f056e3c8a091c7e51932048c16f8866824702bc0c981a7035248e412186eb0b9e1b940b881772236227409182a3109d048e38082f10f3234cc3ca84c90f660ed41d9833b06c6121c26288c31192193c09184a4849721e415d824b0356069c0d4923921f2090c3729149114d1f965f081a7035243e445d424b97c2097c125917f0eca228c36488b709a2218a3b2c25f0ec9092e5f081a905ba092c45192b3043e023c2d98c2285772db443c8be1117230f44398c991196174c28981ab034e06a484e9239048620cc41886eb0dca02a40b8816b22360b6c44d88a5050e41a4455428785ea06ac0d381a904be1bfc0c88f4f1e463ba415c828585760a1414387e49933069c0d490f8987b21e40ec81a70352005c0344c31815e034a418cb6d10f22f846188831106530c65b6887917c20fd41f188b890630f7c418455789ce45fa169c5570a8a192c333424b835606a416982d502e21b941254bef85c23e825f4c2a724552f8606285e904952db643c909d2472069c90281a921f2090c0b586dd244d1cfe0d4821f043a16cc047873e963b19f43624a4f87d613948bf49a583523382156c1a9108e4a1410e4297834e3b9214ac2ad0356069c14b82950db64d62423c1a90ec6047c2fc821e8d93050442346a38d4610dc21d8e1e8d4738842278fe680ff006405d82fd025a198491f8849163a01fc07246a18d461b2435048eb856201c245ec5e922b9222e30386090c4521562b885631d252146329858c860f1bec5f48306909b1774975484b85c62ad2423c1ab03521a2416d4845a50a4aca40bc81711d5210e56c82e5137520ee6c98f73074e3e4241bc6ff17dd209600c86410c9230923c0c70b22e116f63e391b10475150e3c0874a87ab40ec6de8393205104de1e98136864f1774305432184ba47820abc7b30f160f541b289a5231900ae1718156804f44bc3ed4019949e0062010ce5f1c7e10ec81a4019804200ac1908019064e4b1401385428aab10d471e402780424b1c4224021949e222c2488021149e21344454021804e0ff45f08020804f293c013888a8aa30ffc20480bb079900862aa8551004221322aac4910aa10c961b090228647089411082e7042500862a88323064a009c61883fd108a13dc0108495106e))) (q (q (ReplayFast.packedGroup 6 0x323e3778179090d32366a0838b1a31321e44a8666990b221c43181808d131a246434c6b8ca6075a627c5731116192a355c01b0d5531363149142908f1b6442343c380c20f0c0c04c478a7e42c2622c0f30dcd30f607080d9030129ce00d8a7298730acc6344c338e061b7a612c4931439075607981d498471684608c6830ab529ce0088a728cb3196432e855a9817139c4db48f791f6234c15188f6918323046da83591b7923061af88c097df2fbc75883591d752fbe1af8c4c97c32c3c588849312d1146628c8499091e2c52429caab15b22b544298ab897b7229c45b4bd78d0e156a5e6c0f922852f2e7218e50977f35846b6838d1ac92ece2278451089640fa32fc8ad0691196e32f865b0ab52ea609f84c4972b089c09185e70bc622740504b938e06089c09186630e4e229a5c8c5ab0b012e2e919866a8d6b198c33285808d57008c097447f8d561ad42c0406180c211fa5c3c85f016e02325b6cb6d20120d648014b6d86a20d7c80749d593aa3aac80c835320192dae4318bb896af22543344b1da1763612586c1b714a2060443386e694e7007444b4a4f913a0ce2523c12f03012916356862281cb065c0724a4396fe19ac2b98894945b2404469810911bd28361ac8f7e9413339c7cb4a0586b2364204fc14f013e1d424fdc13f09851dce0b6817d01c9027e01887370e52027a298c5972555050e0a18180894715bc6584413894614c429987410ee6104a4f0d22d2515275e4318482939700cc69c49ab8b2e32ca317c62f04f112f6019883e82eb12f40ba44cf80f2133a080c0e517ca040405b49a589222ab24cbc5370b2511fe23f91f0931330743064979a20a4b347c883831ef5083e1fd860e824b0494080406da67e01b209ec20f027a47124a8c5711a0d11862bb8460929f00fc28a4911810e0602479c6eb0b0e23261428348917715ac0d7400f801e22ea456c00f1159222e007888a8c5b003c316481f801e3ca229cc00f0a710a4e00782928e4f003c9a94713801e45420fdc00f03f51bd600792d48de3003c5214629801e18a2311c00f0c451b9e00787128dbf003c989462f801e18ba07cc00f01f11b1600791228d83003c40f463b801e3042309c00f21f5174e00790b88b03003c37a4181801e06022b6c18705be47ac8af451b801e18a461c451992f6122c4bc45178a2e146452384931489146624c91868a2f253c4a8848b12a514560078612899727ec26544d385ca34ca007c6df001e311a267d0e300661c9a19ec491093a25aa00fc5810e89003e007801e84032ab419e8aa8803f32141af8200801f007c5d9800e873f00449004385844a088410582ec852f00fc087420186b2146428d8bc1198106562b7863a82ff15b48b78d06803f132414b851502fe007c37385190d8a133a0bfc2dd0a2a0a5c26486f10dce05fc36f8517070a080400f82eb0c8e134c36081950b66172410b839f048e232426889e11356174c466c2551005232659e89dd183229ca28ac515052e2afa269d2171395133e889898509322ca200fc2970a2a145c00f44cb87be278c26789dc87bf13442738b3e803f007c561439f87be27842688b3c84030a5c28b8201072f0e5c27092dc872f277426589d8870b0a5c28a85170a362c8c59284d113ad0a5e14b84d30a2a146c1cb838507162f5c1cf8297072e134c28a851b07fe0e4c1c288cc873f0a5c26985150a360ffc46442978a2e146c5e6829706f10e5e26985150a360e7c663839717950e7e26985150a360ffc4648d0b0fda0e7c5c844d38de21b7c30586f10dbe1844479851b0a2e134c1bc8911183a331a488c8f30a36145c26983790a2a0e946468b9091e70e2c1c983850de21b7c30585150a3630745c38c8d199923363f68b9489a7134c2a385530a9e2232269c6df09a52326464839d0722342a464cd21070a34c2269c53f0aa6153c06542978a7e145c28d911106f6434414b8ce507522e1a14bc3a3074a2ea2100c5150a2e08044f689df09a627e2100c5150a2e080414b8b2c918f194c32886eb111a474a462c4e30dd914ae27c852a914321e445048c3892e126c4c4485389c634ca075c0eb0886105a00fd133157e135c5714017803e005c03542f187523dea012c02509c60bc442948c186a2371a45fc573223122ee0308b6a8b131bf48c540f3836e03cc2c440c3818600b23e4c6bd0c4a33ac8a2472f826a0b9489c872f0f9204c48ad472f826a44e465d8cd28baf0fd40c9872e85930b24176423d8bae08f20abc4d70ba6055a45cc6f70b6e484245bc6eb0dba19a2459c4f70a5205a490c48b189c6282208ac04701ea118c08a48ad8b0623ca00cc0191b7d22ae00c8d029027006440948a7803239ea452c01922e5228e00c8a0c91430064903489f8032244206ac01901a9227600c935491370064992489980323b8a340c0190d01032e00c80ca827f006409f48978032445244ac0192611224e00c9314911b00648d5471b80321c6a443c019194d1d0e00c8742816f006405b48838032309243cc019227d21d600c91a890df00648ab486d80324392435c01921d121a600c90f290cf00648534863803242a242fc019214100b600c802c8ab700642ad46a185ca334c8dc86a090bb42ec1978dcf2619216e0ec92e085e30bc44664857806e20fe30c8b72804b00a400f8025002e20fc24988b0908f) (ReplayFast.packedGroup 6 0x52428b8caf04961de20e9c65703a60a7228fcb2d093a260a1d5c29921ae219a168c3ab2582147a06cc2d10439006640a884300321c2c01282fd01b2028c0d580a510ce03840c0865b01f6195c62986669087006401281ab15e2089416689ef05d920e611082cd0425205600c860c8cb70b0c165821e8c6318c46cd917b1b2918c63188f75074e3e5a318c3a107363dea167cf570a023a22166c22105820892139d0bb0441006601282fd0b821c2c13980a30356029443385c70cb600643038c3d059e1602139c1ab0b8209cc5214119839a0462162cc65254109ce1628025051a45842e3870b035605e40128c65043a4a84166827310de1b7a162c70b02f2009417e902b0032181c16286de80331c2c2e381ab0032184431380a084fb18c467590f082f309f4012c02502f22e5c350c8c716fd188655884eb92de0a8c54844cf85d2084a18cc0fb03010b4e4bb82a112e906e62e08a4282f3009465985c1004a2dfc5218655034e077441c411f915e2ac208dc4eb09da2d72059c13910e9027615882ec811b1bec8dd4025804a172484b8843004b00940bc9096804b02340dc8225023e1c2c3508065183a0a7c01283fd02ca231c33381f122c208742d28489099e181c06d80e3079e42ec04e83190c422bdc446885105a60cec0c0811b0166270204ec6330b6630742e3809d17820c943038851111a1a0495b46a187f62132244c88712750b4e003835f196d0236169808c85eb1bec61f8814813b216c270809d092a2d8c17a8b34813b266c4a086a0811b0ff4012888f037201941fe80250e16231c3338489011a08848e988a3013a176444e8b410a12214a046c08d037112263858847109a1dcc4c484888373278c0dc485b92f6125458a44e1928612544f941b98372425c69381b88497397c59641b98e1606e48b8860b09c2447c173824a90a703f4425c8c31659092e632824a837306e469242f589da1a820dcc70b0b8e085c8a685c107fa009491d884b07f6181c06d80e3249e4b848158895190e0acc14b82f905ce1604445868b111a22fc428935d0676012c0c0811b18ca0f3c0dc80b392de2b2c5488a5b1542060c28980b3235e0bd409991fe837348ec4ef89c9135a268c53781b906be3b9a425c5c70e1617041fe80250c22176c2ee80a11096156c3128b4125a60c92425c85b10e5009601285c9212e0094421c5c9161627ba374c84b152d1476429884315550c6603382fb063232120c7c863090900960129097004a05e606f8c1d010f34749754025804a08942e3818f004a0594463870b03e201940338c1d043a30e41fd80db01c6181c04382fb0412184c443818116d61632043c025031e08740f88065183a30e41fd90bb0c0e038c06d83cf22c2171c2e085b30e16059446386670c66047c14f92a10046021c14b89850c4222342c6851d12fe1ba40bc8007234e27ac265835f1a8125fe8ef8659030219c4345847d09821324013897f06e634ca4c2c51d17820e5c428800700ea22744c285091a2130e6385884d099f211c3b984898cbe0c92012c02505a7086c84b428780ce217c43180f9091104be1ca84ce804b063c158829f00ca34841e783fb18720a1c7b082dd0a3a34cc097890d004904be014854d0e1604bc32a90cb05a610742654c398e16231c61c91d311461764333889d195f127424b89689873063c046c2b103e2348446380e301b61c2c333808d05da0bec4438180811b085c30380db07f6019c0b781790b02222c446858d16d6023497a90f705d928a62e489ee831f278c0c749ef8e0a228c30585d9195d278e3b182b29277021c10944df8a3a27bc26f493586e628a20c7d2e1031d1a6e07c853889c31c2c61c44df9042137c27089e2831f348463280df0e160acc88f82e7031e182c8b8824ba3a208820c7c70b0566447c69082e705f20fec10b914d0c0e1c2c2e085c7112a1604338923b183a16cc16e902b052e0f3c33386330c4622fc446868b0b1a0cec5e0841d08de132469586f9004e1a6c0d8818f103224ec12589349a5712744b94c399872182a013c6f9004e147a693c21b1a4b047c1594d218e1618343088c1d1a3b3eb41924985892212744c24d178caa3b5a68ac6bb02c9342e07180db0301196632c85809a13099481381ae9a0f1c2c4514d03912a11b2378c895190e1a942c0408981120dea162c2c50de129be60e8a6f1f1d33e680d8daf074e401a528c399074236aa088c03f20560442079ca5101e52ee62a39102860f19cc1834b41913a4932523c16f011a219a518c2d9027218bc16a4a21825a2ee41488850943f0bf4433802d030203ec14e4a198d560602500c13f2675252e1c18dcc820343bc08044d5929628c21cbc6c5148d05260a48b3b165a13544ef414982920e5a09bca17142628645108a01026e287a192cb4120720d541924cef86b60d7c6954ce78072355a672c65d0b1928be0938a2e99c3177c0e9445788ae35ca666c2fb03011b0e0b288a70d85174e2e980f908e5332e1c38dcc998f4134818835320fd330630c8ed2985f3304617487190e228f2660c395213532ee32a812e996748bc5bf4caf914e0282653c3611ef1328e06e8ca2945f1084241494b9296124c5174ca381ae174c42f4bd7a126255a341c2db0d062f5a650cbb31cc5326604183cc9823188c31484728c270bec2c086131821)) (q (ReplayFast.packedGroup 6 0x48ec22bca0f065e15f422b4813921a48740bb83cd061f12f41bf414385f20c3c1738142886311d427e889f10250bc62188d8f05e23dda218c43107460e946cd44319f3e0e9c6cb42c782b611cc2a7837708610a76163829d05d911563208649141e1d0c04c86b48223044441d417988aa05e2438c447089e38323b9cf9506b23e02334c893014118b66d28990832f065c12d825114a90c7e3818668816f02dc0388a270eba493c29f8577063e2a922d3cd4b08e915a6323927c89ab0b9c94544bd8b4e2e4222bc4b908dd0f4e51f83ef14790c7e050933e807322bc01c80351ab50c1650b824194ae094456042078d7649f20cbcab3049a297209bd02f0ad24172097cbc124d21794142410b982a49f205bc071268201c4097876300e2289c51581d30eba43bc486810b025e45a4530923b0442039405a870f032e0c54173809900822c2c05b91e923c604da097ca2b021601c48778a270eba24348f4877303a604bc3818221044a0b7414e81d5040e0f4c4728801063e23d4272851909aa191c699829f0cd5081e655820701422e4c634412f8216074c0388a27145608841128a65100208cc877875d121a47a402088e5063e04bc02b83d305da139410482c7005a351c4d7907a826f04dc7c688f513022b041288a6c847b48c410e412f900223d461289548217289c3ae8071021645a4530923b00821dcc0cb8c3b01ca02d43878315145643bc48681d304420b9c19191d10a7e16a431689ad10e20ce4542845708662b047a989751d2612f47d2410b945626b40388a270eba47a4020877303a604bc3818221044a0a740ea823d0215075602b824103a90a7635492f083ab1b7c0ea423d8cae4bf48e0846c825f01c45138a2b0442089453282dd03ea26b4877875d121a47a406481d3025e042c32b829d046f0b34176412f83a606dc4d682371b2a3e5c748812f1f1508de4cb8afd13020634182878d0ece29b411b823d0baa2c9a536ca71092629d2532c20305d928ae60e8a279442012c1924a219442329c7ba4a2186b6282e1af8f94903f1c3c3b1881f1edd042e15980d903ba042c7ad40f581ea0a5a47acf8d14da0e2447a4a07859a09ea2d4c5ad0b521ad24f1d2430d69272617e8657103d21b6332886c82f343f40bc49afa0b60e546e849ad935e27244d68d9a93930e841c38d92935f36547c583951f2d26b61c48f909353151c76a9194933b26747f583511fe5268e2d1886b0cd526761ac835f1fc125fe01d897e93370c9405080db2435266636891bc93171c0c5ab4947876e4a0c61448ab8e1a199a451cd731d160e3c74746859d7a25322b4c38f1ba5044608891d91b35126641788a488b3282c4008499128e3222221c5cb0de104461c6811087f745741be837b0d0a1ad21e9c8ab1146096c4ce431f9002042c57e83fb07a629e2167d1431cc104461ca8d8e80073d5c6c580351ec615a403880c920560b3c744843321be04bc3a88f590e52000c0888e01088611640a78f65063e3d7a28cc5191315147e461851e932f260457e82a70215146621985190a2e096c4c9c997132626624cbc48f1d45263e2c08cab0131262e5358be104b6145a4c4ca7f1415261642b8fda930700d4673497f806600dc6b0417982f214041968e9725323a1a4bdd02102ff05fc1af817892eb17cc7768e94929b26cc9a3928a915722ac4e94487890e1204093831e816f02dc0724943940e28ac51f894d098a289a221cf571c02110c7ae40d981b245aa119c71b04651bc638186f082ff3a4c7bc8fa51ea218640bf494197e2486a45cc7430795092643c8248915f363c0188e029157267412689ae9147267412889a8847f073411f489f8a9e262a447cf790a023a4a409c47508e613dc218423f847e204a441c9b715322b0c17189b7157e06c4561438b91060e2c75c83931aed0e2e1c5838f1afd220e6bd8eb3074a3b1a439cabb157e124c4b2486d8cc6207c44e48679eb2362c1c78f56904b15844cb46c18e36209233cc6790d81204e38d8812898b063426248539ec22daa1efc4e507bd1f2622e87c8909b135c45c48438a7e227a0d2c54f0349205638d8882827b1c6c43640bd817a04f2295c7070a551de61f1917c8e37427400b4713895a116c29f837f0046150421746c38b8a16fc00c80170ab503ce0db80f28bfb1bdc2fe46c18dc6263a32dd22f08d916f62d1815a898b175462443fd80361c4a1fdc25b14c90b4e12985bc85270bf414942c588663b62148c1ab0e35046e26f811b13d9083e223820e84972ecc736420f889a32820e9c01900e105e67be8f4d1d16215c701401987fa006206ccaef05a5009662e8a1e80331c2c06c85c9004a195c17e86c1003205e497991710c16176c36182e918ba05265ff806e82532bac55882e51381036609480250cae2bc400c870b02f20bf462e90ad02920fec30386df03a6092c10780d91442342a06ccc5d215a0b2406c82c4841f00940bc801902524b8432b8c5d215a052438582fd041e2232125c02502f2006409492e10cae3174856814901b61c2c2e382fd22c20734455820f9116199a0e9cb130049052601286570e1600640bc861121de338414e4129804a195c00c870b02f2083c30692f322e2182c2ed85d921fe074c0968129052205dc0b4816f01be01bc90f92e118ca00fc8ae8667113a142426280fd25ae) (ReplayFast.packedGroup 6 0x943878315042a01a44868179150a0b1a0bcc17907a60f9478041799c2e17dc12080d987ca2ba2012c00300e2037c9a08019236a00f4208802501b101b6001807101be4d040ad8003215a016403880df003200f491980a100da0f643b940d9838203620adc00300e2037c85680590649052609f84c682870bf405b920a81ef1b6c18940d992aa05244ae824d12f902de07b8318800703640014025972a32aa001c00323e6000c038802518ca01042088c1d249e14fc6678cab064500960018025066215042bb866b016e487c02a902b18ca4b8403880410822307411182b2804b000c0ba80b700063074038921f0eb2038c0298c6525c20104208924305661b1432b92fd0586009201cc6a501e621aa001c071016e00e4632814301c60324001804b03a6056c3869179032e0c5418083170d7a2bc40bc88af182a39f40d28323044e09843b6874b17de25fc80f41978006012c124815b00e200e40a180510006012c17e80b725c2038c0e9866504fa45e43ac82210d7a0a740ea81a514ca262424d895482b700e40ad871505f201c405b814301c6036c001804b15e24bc4333863b0ca219545e68e61034a286a0adc0390cd60acc38686570ccd052612d8958807301c40a1819702b6077438780b701c60c5401c8003009609440a1819700e2077405b800300961c3c1198763182a038c18a82e726ae243477d8055029108ce0a1819702b6077438780b700e2038c18a80390006012c1198251834a145a01cc1b72296161441e80388467074c0ee80b700e2038c3878315032e056c0a1800300964d5c31284570073452c31d853d007107760ad8197028601c41598c690006012c0e985190caa4d5c76b86250c9614f48a581dd195611620cbc15b028602dc03880e301b6000c0e9866b25e2028415982f90e1e199c31d86510caa32ac5e68e610a2e0fec128896914fa124c53d415b828601c4001804b03a62bc43bf85188287065c0ad80710e1a45e427b80b72056319407180db0006012c119845d26ae4474124831702860c52124c2b30b5108ce386866b08e6028498192430a35065e03880b702b6195c578870d25c2036c00181d30cda199c0cb86410c920bf41248879039a12f4123415b80e2056c61d80030096074c20f81d3000601c40ad8c3b04661154324864110f2191c05b82cb23420bb43ac42cb83a6000c0ad80711876115411986490c8202dc06d82cb049116a64ce924503ce2fba22bd20507fd11560ad866a883f20044ce8bef093a079c4aa42c385860bb2163c949149612544a9415b82b61c3c0388af105f202dc06d80030096074c9708c6520560ffc20f82c70c92190441d874307990b1e05082c70799107e32a93572606204c20f86490e8506965b78bef06be0d440ed8f08832f065c7d4415b83a6000c05b804b00e2036c15982fd0efe3194815845707fe08cc2d48759044202640ad81a508a9056e0ad899a8b53038c13e85bd1335115e1ff85e908ad12f62d4889c88af0ffc22b83cd0d6a0b1a243cbbf17960e541d38e3887f7264c535431d91d20882001cc6500050b2e4d48568852712f41bc40038006036681582968007000c06c8175992619aa06cc003249e15dc29f902b183a0104050889701b20c8c15940d9800602dc927921f00aa150481592e10082104460e822300e100e6354864a8007036401c8071016e05d461d831d000505d67b880d905660be414986650cc600e405b807101c601641de894081b300e406c80b702ea0c7428f417582ea014632b805082eb0bf41498039016e19940ba811105e20b2c1fd4175816e01c406c8657052619940ba887307f22f047b8417585fa038c06d877f025a432402c83bd02ea342a218cbd10a9e3202165c57d07721b7a149d0210072036405b8f71128e044455c40398072036403892e1016e038c1e781d302161c0c35c86bb0d4a0a4c29491250c760ffc90282b30c7e16cc76b81dd0ca64ccc43342938cae3b5c13ec5730cca272466d927d0a5220bc3528c330e860ffa0bcc66305660be440f417582ea1a6a01cc66b00720acc387866701363dc201cc65700e2036405b81d308da199c783870d07fe0a4c32b86670e1a028417e803901b60f3402c834b025a432468588f504fa2eac0bc422381c6036c17e8657004a342c63c827b0596088a06cc431016e036418ec1110527251c7b841a5a486278c1dc83fa81b303647b880b700e22f041fc887281b3069421880b70caa036408882f1128e121a06cc1a5086240ac05b807101c6036c2d68c3b18d2000c18e829b21b2314c14991828007036400145ad834a10c47b886652486195497080b700e2038c0e98059077a278c4a090c908ba14a41ff8341113a1a1c2d691471939250685182b3062a263c11041a5886240ac4a0815b022206920adc47308ea056c2568c56834b25ec0d28a06928311cc23a8655083a11b44558504886301c421886490c8e16cc05b80db079e074c2b48bf125223c1c2d08ed51352278c61d81dd10ce1b7c18e870d24d22502433c943248a219a218d02b00e202dc0e9847508e616f447a870d260610c247ac0a101b60ffc1e68059013611b4783834b146627aa472cea1157509de8f7862701f703ec07b8ccd04ed22be8a5863b0a7a1524977864a86d714141b5483b8c92190433183fb097a1d0c44e86b510a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13fa164c6db12b50a9656088fd04be2a9a13ac0b704e90a3e8d1877e82fb05f437987ea849731fc26684e5137d09163f583c70bca0d2a11ecc1d005108ce2a582ec82b7097c540405ba146283c02d40f591be139448340ef81de00c401b8d7c81df37b40198d66817f2a7c3d38aac8053000c01480ef017e0be431e40bf81de00a405f82ed05f618f205fc0bf01de00a40b280f501be16b4003833b046503d60778573005208f205fc02901de169c07780f500520d2486a80bf0cc6056a05fc017007a100c05f85bc81df03bc07a832481df0ac41da80db01c6037c033802901de0b2416e821705da091417d80df00ce0f3c0f885b3053e092c4438d0b08220a3c17d80db01c60f3c648868905b61b8c36c86e50a360a4c730847307f21472125c2d710b1091601482c9076a091417682fb05ba036c07183cf0b66092c16b8887054a0bb410b84e085af048c4428c1911210a9644f82a4859300a41da80df01c6036c12280f5055e0b5c10e816505910b5e0b280df043a169424483bd25e20b5a1dec0c316d90b261648023254a02da164c85f041209d2077c10f01de14548eb80230dde1b8416492a4876b23ac12280f511ce3dc2122c1f1076a085c0508244876b07c41de803d04320ed461a8348877b03d4014821d04060ef415880c313a90e7e1cf920c877b07c405086368693005466a427d817e0f2a111c2fb04e903d607a80290b3e49f40504173840a0ed2085c059077903d624c8059005203d42b9810b1e0e2fc4464410b81ea000c24c802901be15cc03380591e0e17e42d6927d02162fc41a581730b4a3a845c340f5800612640338029053e09f415893412482026c02c8f070bf20d241a582850b46280426290ef268627ac07a8475041e046c111851c84fb01640018029053e3c1c1a4834b07f20ac4361827d079e1424107851c8d87000c07180db2482019c28a44c58146218c2774499893200a400181f1056213142d3c017096216b2262c0590136199c3868f07069248145b388e711510b2617682fb0591126604d88eb00b200a486a8a6902b5092e26289c282b7005c204870d0cce1b0c95285ac805300a40ad85cb04960c9444b882f01420ffc68a874284971bcc375883c8053056c2e185cb000600a40f8886710262142014c82f02b61d8c2e185cb0b66000c0f88067115e0c9442883cf01b60ffc24c83cd0052059444c810f05ba1aec35f85a70ee6092c44448af8e06026c97e8667107a1ae400384b106be0ffc1db8c8d0a3d216e1af8cfa82b7005c2e185cb10b61bcc0ad80170cd2100a42dc85b002e170c2e584090962056e0ad83249153282c7ba48978e0649fc05048678e0612648bc86bf02c9218600b8c591135204e0cc870319fe3d84409485b802e170c2e5806d02da204a41ec5c30b9611b468a815a907707c4001482180b229a240fc25514b1204e38192bb190d200612a89bc898b269c4da8937098a26c23fdc05d24ed1e764b888d304ae255a164c1810592160202ed14700b903068e480c1018a0d1a02ec05d00c614f4654477f968613645b24773824622a44308c1911691db673b928a88b305bc22c43b5876a090a38ac8fd1582095c52b46e99b621fec80446c38b5a0bec176468b9b1a3d9c1c78f688d0b1c34643463d8bf216b231dd1472306091c201816b25d918de9028cab0805188e8a389b3141d1856558825f15d117de56b8bfd155516f644f8f070ae64ccc94883cc8b5b3c1c436810a827b2514864927680bb451c031813d00ba090a270d2f105b50cee17c82fb0185074619d8614839f138424e8491127d016e64181cf03a2016c1e640c386e61ba461040bf817e030a2d4c7430aa916168e584028b0729245e1455586823392285c0f311491236246849b12d511562858454897b12f42424389a0520e246de45438afe337a299cab11522296c4b784c515d114664dd8ab909b22b4a275c6db09d50b864b0897305c2258a28bd03b1bb60e3c833411b82362082275c6e30dd61962067c097019d131e01a8d7c897b1b8c37586ef0cb112c6677800681f703ec13c449393862bb41718aa288fb0e3c1d3906a864f0064193860c88b31a04263440187320e1c8024327864e100222bc08512210d1600c80170d4107e61a283470a8e07e214ec653053911561dd81808887401c808838d203501f603e8c988853022c342441f921e23ea208c177148d0fee52286a5115a1b0a18ac31507f60e941d38ffe87f736a41d18da687a7269442d4319867a13aa13ec47308fa09f218acfed1fd20ea46d14313814e33c2163c8ef058d0b2e314842884db09b492242c789ee44c2128c57504a10b0e1e6840285530aa42a1901e854b02dc13c406180c20f32150c01908010a7632a834a84970cac125427d88e611d423d89ea8037006c00e84b1001d09ee31e85330c6d09b613689630542257a136c2a7054a2a22128c4670661093624a8ae0849302dc13d42418736402a119ccad06ba32da010ce5f0042112c2aa41798cca188c0bc420f841e092a111c36106b640ea0eec35b21310756816879d04da40f41d08dba83a70f8c61841c1827e02220d2ccc11d3d065e55389b705ca2b0a0bcc68b0d69056e24c85830de101b62e1844280d30e6c4a540259b922a3a001c06d000601c406f80dd02b64d0485680590fda015400c803d0822) (q (ReplayFast.packedGroup 6 0xa141e4816b180a23c4248849525da23622d8c5311c8a0d7c7334539876e30a20f7cead218a07ba298ce670a6235bc29c85b10d97037c359c041239d14c629885399cba0d8473345319be600cc7338565183a39a429c92e90e921d443a687bb0e521fcc2988e4d06b2399a2fdc39500f24ba44d58597072a256426d86ca8b2315943d587bb0ea61fc40d9859121c100263f887f70f761d4c00481b28a73399c29c8df28b630d64726453983d2384a298c1030fc2394a275c3b7253510be2d184ad17a2372c011842f0a721504359860917e112c61ca905c87570d049ab42ab912e196207bc2ab01ee0eaa20dc5e30b610f4e4e9815b11c108c692082312486492218cc31907a508c60ec8337000e08c4039843308d61eb41af84b110b632340418946875b06dc0f942c195d20064483425180ae256a120c2c1157d07fe0609198821f03c408741ef80664a4a0edcc690de106f61208cf883431ddc40e416d831a1bfc2c881ef0619051e55389b705be2a62026c4d90759012638890bf02da006400b85c70b821a141288019002e171c2e08895108e34742c0400d89d61202005cf3f009a002c79e83611e7d002e60e88f480033f7400083611fa100067aa81a11df23a940008fc700161d240a38fb502063322005c0011f8e06f4752897d1fbe15ac0d08ef903b61d6c3aa87b716f23ef4081926d076e3ed4797803b0b322f4c0ff8da1001600348888cdf094207e429b847708363f542568fd9088e1d7a000c1bd1d4a25f47ef81a11df2076c2988da100020e347da80451fba17ec3a4874d0eaa1dbc56488550092032403545fb92fa3f7c000838d1f6a0e447ec8ea50ad6068477c81db19624c7470e4001837a3a944be8fdf0ad6068477c81db0bf6407c0008fdd1f5e437456445fb92fa3f7c3a687f31f5e3f7229ac0df104114c64be8fdf1d4a15ac0d08ef903b600cc97487490ea21d343dd87290fe61f820decea512fa3f7c2b581a11df2076c0de8da101264ba43a8874d0e521fcc29a8fc70a62272a29ac1a11df208a4797926d199106f60d08ef904520d9c79741a19fba3d540de85f51fbe17ec7e881a1183a3ed402b85ed019210241a98fbd0b164cbc1a541bd9fba14d40de8c1d1fbd06f64c58041034203240de498b9d4a3d547ee81e90aca3ed40a5874d0fe64a3c1a98fc71f7a3f741ae853b1fa106867aa8fdd03423ed41a98fbd1316012a0d0cfdd1eaa25f47ef80571d4a010403789910342433c6d041a18bea07a42b28093034126467ee8fd113160d5c7de498b83e23f747aa897d1fbe17d402b8ea503d215942c5834b21b249dc1138d08931308541234983928a43643fd4981895a26ca4becfdd183a14d61af8fb483434ba40d0874b0a6a4a724bdc99f05ca28524bac659101d06c633a82e3036125ae18780230a71258612f8c73106119de54b8677155d19ee54382a312c116c633d85b080731c0c01c898a885310a410f41e18db607824aec5110a1e2cca4adc1f300052566019926f181125560ec800280c305dc0304953a452101a4a5d0f5245a483a4a4c5e9079226cc12349438dbe32ea293c481191e149c2c0469ba6564cba293c4af0d350ffe29385290e22100a150c2a107fd1de61b2872d0f5e1de24a0c1b7240924fe1b28778861b096c153830c8c1f0fdc30741d38dfe074a49dc06500052446928932f1781243e4bf898291eb037c11048e980320f62467c56f035e1d3c3f386392496185c7e448cb844233d410482ec91933d5c3d68e8891730a8c54548b389ee107445985290dc6352245ac2ed0a0e46b485d8688915f030450748998b9200a21e6ca0f079a05c40b58177138e311244bc51d0d0105560c2809702a9224697892fa91131074147433f8d260cfa442ccb919550fbe0c3818312c503661f783e701b10fbe55f83ef1581219e22d93428b37166c8584861803208f242cc575005121562fa8264909f409c1324843956634cc574477f8caa11b221ac01900510c8e3bf8b5a858345fc5534275858209d2072c435089241da05ac0e5016a0c8a41ec171247a4c5a40fc53f11711b2e2b586cb25d1204e73a8f6a901f22b41a545179d8a3ad21eac51725020f523d3caab103e2b5a3bfd21316211dce2bb933c8c7b030431144e98ee613a431e47739586302c55f475f87461eb2397ce831ce608a474846f38ebe30da25ad34107b1022625a808888fb11f41ca90288ddf00a411046e1985e30b2361c5610c69190e52f8aed04aa2ad231ec9c509ca2baa125c24b13822b8c26c8abe848329441208db28c5f215474585651ef110860118421031d16b638585ac8c23070c9024223844618ba2d6ccc30c21137e4678938826f137c47e406980d204da2d3c50d0a22144c5a6459f849e295a2aac16f2289135e07981d6899745b410e428f851e132c4ef89ff09ae27e2042c2131276021450c44e989c613b44e044df954e094c52b438989be2b5457584e9157d01a603483888a97495440781131405142e32186a50d5a142a1e1c4db0785078e0f18dde87bf49c4430428f87be0a3a28ec5e50aa9140e2a68d0689ff1c6c42144e1802e006446544cd802e006444844c5802e00644274499802e006445a44758ac2140a1e3c1a716190bf617e85148787063439743b58dde0f0a14cc41105310a6e0e1829a8677070c12142d789ca) (ReplayFast.packedGroup 6 0xa2652b8aa704aa2b0213cc49b15fd09c600c85c70b821c2c00b8c8683f30edc0fc424da33a295211cc4311c1d074e5538ac1156e074c47e41e3889a113c2d84179800e05e209cce3302720d647154139827238a409486b283931d6c3aa81e28253072471481290eb20d0c71741c99c6600640948e35039208e471785f3158108e60948758839304a471a81c91c5a0e1c1ca8e2f01be357a0e4c1291c6a07246af83a10eb238ba0e4c0df014602940e48c4706f907260948e351c5e0e7405d81c91c62423c00181f10cd5072600381290146059400180dd10be02dc21441a181e6087209cc35f1c6504a67198c1d06be38a2090c04717bd02f61808197003246cc18083e7027202f41538491024246742ea829f05460bfc32b81c9060606341b982dd02ca014409484e90342180486c85b304e221d411241a186020cf409440bd860202f209cc97305ca24da090c0c305ba059405c82030342471c12386e50bc60b6409c823904f247bc05e8541053e2d5a05ec197003246cc06182dd017a0b9449b8121233a02e45e282030342090c4df914704d206dc4dc815704721df490a82fe847302e410182430386000a090c2e5126e063400c91b30b6e09542ea83e70d9d02f60cb80192366030c16e89c50242061c14492d10f2a1e343ef87b30ece0ec405e919d051a2edc0fa8239159e0934001428d800e06640b28ae725b62b3c05d925107f2000c44386c5261601fc12240bd81722f1410181a1017a090c573832f228e0a348ee8ace851300648d980c304b6190c24880b904060cea090c0192366030c16e81650242096c3218491017202ce10182470486071437291db01660b62090c2ff12e604840cb89c5030e00648d980c305ba4b443c887950ef61f7c1d884210172080c0d0824304d206dc1444421938a061c00c91b325a21e343b387950f66030c16e919d00060934567823925b607d45db8ae6849b001c4b980c305ba05949288067110e13bc051886304990ec60cb812909d24c6217fc9b115120b9454a42fb99ea4ab411242f9851e065c80b42318ad615947d1418383064a5426f4007a4a6001a03ac42110e9001e1d8800705f60bfc11882f900ea2e841c78d192516087217cc23105f632dc17c814680eb023c03a4231800e08c49208baf1a820e9460b8955088e1eb2118cba100eb08c403a41e182ca11b44178653114a078223cd06121060e546eb431b895a372c4b5401f8636007a218c43106be380a218cde5086207640ef92871be910c623c85751c2237942188e0d06b238140818e070bf61b2c6ad4431a3e610c423cc3611c1110c62bb855d0b62116c7058617086618e46f285751c22202c3a992e917f2356a002c005075210c423c932b20a511e623e8005074210c41d48103265641e2218c00508fa0ea41d0871308f210c43ba931d20a51dd6081931d20f111e61d083a908fa1dd442d84788eeb1dd40819053067241423bad079067241ca389d0810206415a23ccecf02063b02218ce5902063922002cd8108fa00146e9839d1bb611e46ec83398e26116c19c8013002a10c223cc0051ba60e746ed88a708f2216c6b54479800a374c1ce931d1bb5105e2b58c0d0f7d001623e87751ad6040c6e38479066e378497b856b086611a42318ddb1bb21a4430b8859100a202c3db8753082e001486f447988ee11e46ec8463085a150499e4775a3e610cc6498de10ffe1d3c3f387751bb2116c6ed880d8d2209ea3bac56b258511f623e838d072a17446de880d0eea15ac44b931d1ad5225e44b88a7a656378244bc7ff2586211c6ec45d188fa0e342e8838717f240ba2e8c47d070e20348478bf921021dd42b591b508d2116c72c85d120e5216e2b585d0901b11f41c883951bb60e1c5fc90788eeb11f41c38ecf08fa0e545fc8d8089633a743ba447d896237341d490670b6611f498e880c90b310e458d480d8b6612c46e6847d0752419c7278ec90ad62034831884788b647ca406d1f308ce41b42e8d2c30ffd12c62588bf920b912c670a83cf096220348da44458ba2111240ec45b236920361c38e15073a419c847906d08b6418c30b84691c9e10cc764803716e512c625883a1199512c62588dd28fef08c465145fb8ad617ea186c18d0619108600a84208a17069c28543fd84620ff22b8c7070ae1183e388860e80c31bac03047e1855e000a3bbc329121d17e62e3885881e700640794299a1ae0a622dec5f90b791c1617d8a30891306a424443fb8e0a0fea3afc8a725f51ce632392fa8b9706642d6c4f7232115c633e8b168767006411280f304390556386866d00a231aa057c0af026a0d940aa87390f5e1f0c1d986d110190fc62ee801907e1060e0c18185030e2352079c0f30b4a15c42e688590cd515c62e580f30b4a06a4681449192f62892079c5a50ae617342d281a9114e1ab435280f3183a00a44ad43c5817220521a6c485069a120a1a0c7ed005105f6248834102fa3c1a1a1c35d1c6505f62f2817d0a9a01b21a0c5e5078a0d041a185ac8ac715c476785631d6915c62b28571205d16462c886ff0df62d122c8cb070dee2c22248c4910bca1fac0b583c506864bb41428a69075e474c4d6806b005e2d9c7cb8e911f2a3e2c6ca859106e10b3e21982ce899f08942678220892317941e2804b0bca0f141a083430b5a17943f583c50682))) (q (q (ReplayFast.packedGroup 6 0x864380807d0a1a07a453187490ea21d3c3dd87b70fa61f9c03d85cf0b4649d45db8151099600a49a7811f0a56030a0a8c50f0a1a10cc99684ab24d6108c3c3869509e606540a88765193e20aa03ec219077e0a2c03e824f988631d43f68bfb18c200ec3fe87490f7601ec63384eb06a6318a03ec21905161084150914701c21824303808f02ba1b34288850d0436171c2e085c9049e2edc03e8afb16c6206c4f9407d8032005c21482ab0d02162c03e92ac849f0064287850d12622a0c129824f16320aec52644218516144c287851107ee10849978b4a8843172410d828b07ee038410c808f0a2605743668511176e4cbc4f38af910362d3a145c28b0e221fb43f282190e020efc36b803b0ffa1d243dd807b0b9e440494d428b904e1fb43f282190e0217b41df850d0dae00ec3fe87490f7601ec2e7929b0bba451c8df828a879b0a840d1852107dd0efe1df8d55183a33a41af8d5086db0e341b643bf88422eb41df8ce9074e0f321dfc4a51aa2109c1df8d22884f10845d68395079910865fc84a4879b038463e43bf82060d64682428185020f3213cc50d160a1444580850f160625dc38688b304f108d627d8234870f11f483f40c7870e0b2c1df84030bbe4b5c063842a88171c44305433b9c6e0d64720431f844e001a12dc431190d090e20584a8838b00a411241c38b8a16fc210416d84b605b2003c007000504a6016842713f5046e283843c817302e40e18cab18961bac2b640b3816e00b2003ca59000e046c16e80b313760b7c54e411b94b2046c0e281c70172001c180812300ce20ec18f812901e631a4123412981720064967802d02520bb48cf820304860374932412980e600640948759102618b218fc0b906760c7c3288815114a47cc2bc4243a33e080c2f188b710d608820a4c0fd01c1046e52c80070602048c05c8243040603cc65585e70dca13fc90281490ebe0bb444288e90eb2046c80b4507851227620a4c17310be019c03280b9048632ac37286eb240a16040cc90bb01f20524283833b1155160665580a1067614222b6c06500ce287a149c2c10cfa0a4a003c0070a87488c001431b8dee4882003c12314ce25a4003849d1621006e24e8968800f4d0457f870d033202e44b4801907f212542c28b0f0caa1a6c03989bd0036149c00385e319b6028200dc0b900c6017465585f10406006c96940078caa24349ab81270256001c43a8486800f001c18d442f800e10ba155c0070555076e00381da88af001c22b451b800e25d2006c00700191456003880e879b001c1e64275800e09d2042c00701091156003845480db001c03642cb800e0b2a1fdc00707f513be0038c4c8493001c124401b800e006a187c007061d137e00385d2816f001c05b4293800e0a4a269c007131d11fe003847e8933001c4364287800e0a1a248c0071a1510c60038c4e8853001c32c4421800e1bc21cbc007072d103e0038c1087df001c32f43db800e1ad21e2c007129d0ec6003851a801f001c00743a1800e22b21cec00711150e1e00386f486e7001c3144309800e1b9a17cc00710910bd6003840e81f3001c07c42db800e1b1216cc0070a290b0600385808303001c0c042bfa43210746ba42a589ce06245f9910f184d084e003845704250a3643c918285174abc160426990fa164a11ac623054105ce0098172828715942a141378406087a070c14301c22592078c6c1260503861468aa705160a9400c828d046a164409b82f5031a0a8c18487910f1a1dec3c1826901c207d44db8a9923862b0a070c13705ea0a941518019051a08d42c8818d05160c243c8877b04d23b6c15182a500320a3411a8591031a0a2c18487910ef604dc61a82f5038a09a438d80a5014621d40788137228e460c2f1910b054600642c8818d06121e443bd8c35036e489437280b90e360bb415f819901c2478c6a383d905f10afe003818110c62aea078c2a3054a006414682350b22063414583090f221dec09b8c35036e489417a826901e20bb409c89b711ca0a22134c71b0406468461a86e5036e4854134888705b50a2e152828d05ea04dc16e80b3028d09fe3c8878d0ef61e0c15f828a846b050c13f828d026e0bd41528373028e00644db8ac112ca2a9c54c83ef0dfe22e418487910ef60b640db922515760cec11a828900e62ae42d884490ad90b661468aa704fe259445c83ef00322b0437f83090f1a1e0c09b82f506e62a6461a8cab03ea03cc36e86e523362af417a813706764bec41184c9051215b20a1c14315150a961468183054905c62e085c70bbe1c6c101919f21f205c40e3855b0c2618ac3414183800e0bd409b828d070e051c38d88c70bbe1c2c2c086710f0217042e385b326220f3c9838183154e2b0c16c8882870f001c3c085c70e36231c2ef870b0b02080c61181c721f10dce17480b28677191431f83c482870bd409b82af0386195c40391b702860cea146c2f524460bd4158828d067502ce05c871b0165050e05c871b23f2070c0a1820510bd0d0e45c8aa6867725941528317093a2afa0b9c02302e50cbe1f983db12250c1627384d285ff195490c42f592aa285a16cc8950d0a19b4319829f05e90a362f6849905b104de09b828d003223f42cf8a16826f0a342f68499026e0b6615886a0851b1c541829223026d0a264b28109157104de1448019026d) (ReplayFast.packedGroup 6 0x2c441583330a1e430c29e853f0f321b5c0a88391088a173c2559103083a0d64934840482a31a4499487d3101209ea058c787084e01ec32783bf0d2247cc23184ab0c2e4cb43db88050d861e6204fc09f077e01ec32780b10f0e1b5c22481e68163027c1df807b0c9e1b5c05887e5089a00d42b383a7065a12943d140b1816212ac19c85cf0dae144c1b887ab0ea602c425587ff022a20aa058c0b10fca05443c3827308d220ac42d86d684e710e499687bf0ea61b5c3ff8073105505461d4843e816300d4229409f877e108c04f8035074e450421e80b1013e0efc21183a704e60f841b4856702a207ba1b4c50f095a0da459583b708be0d445e743e1806a159c1d3832d0f3e1f441f087a30ea6438c6094273877e108c058809f006a159c1d3832d0f3e1f441f087a30ea61ffc60983bf084602c404f82730d26159c1d381510882038463344418daa143c0ae81630d9a143425683691676148c1fb83f913ba2cf448b832114760d7c0708a410daa180c834827884e700d42b383a7065a1e8c3a987ff0f3e1f441f0850f0a1a09cc60984ad16562cfc27e8b3a84e700d42b383a7065a1e8c3a987ff02a2301a04fc273095202c421183bf108e045404f8bb117c6079e1f087d50ea620d204fc3bf084602c40f384a904e6211c08a809f0882040c27944418162108c03d83bf0a22143434883a907c21f543e887530fea1ffc8528bf71366132c2b88440813f301c6898bd507c2027c3ff42738952079c0588423077e09cc686932d0f7e1ee43a987cf07c2344c98e8bd50ffe301a139c4a908461444286810309e247cc1399357166a0ea427584f389fe33da275c5110a1a13ec2754273820609cc90e86db116509ce03d85710162108c04783bf09e609ca27fc3591a8513ce28883f707f213cc48a892f0b6e24b2279c6d502ba058c366851109e62ce45948b370d2213dc1908d3718261ef497444f3812e27dc2db89f489e3144c28785110a1a13c44ae8b5f16960fe4494809713e113c6081935689d72d8c4f985b7012e2d8400c892a89bb144c2888b29163e0edc9ab44cb9662107459c444188822cb2257c5130a1a169c20e8b4889530efc60084230162079c6628281095233441d48cd7011e260403d8220895300cc20bc4172659079e05883bf08460e540f382808883143c288850d166a107459d41e78a260dc43d4871d265a1eec3f887ab0ea61cac1ca85970ace1b540ae81630d9a079c22089cb25d20c842dd4441908e303a0f3c3950a260dc43d487d126521c749968d371826144c1b887ab0ea61ffc08a8be281630efc21984270162113499a92f719ad02c62198423077e079c2268441263a12a466280b10a9e49545e844a98a2630041b887ab094b1d4c87144418866113422891f31791079e220844d03cd114e1d39140888310cc8f9443d81c231b2217c5110a1a2cd2215c395074e3312213c449077d068603c85130a1e0e4c99181a0884701ec2118ce30856109c68083591a9910ae03d83bf08a211245f5931d1a89109e03d842319c6040c68f83bf1a9a306c21387490f761edc1b7932d072634fc8f9845b1a89109e03d8c76884701ec210c35f1a990f861d4932886e717d463043698a26143c2888b211646107458f428181c231820d0c50f0a1a0e4c278407b983a01ea0a8c38f06de1e94601407b80f619aa03ec35119ed01ee0a8807d00f60efc2fc802901c217040d082810c0e18241b481fd83fa2e121b4c019002e17b41b48cdd0ac2300401981e903661d243a587b70e324cb466883730ab615ec2c9436981c20cd61d2828b86be350a140c6c90f0e0e943f241a183421f94127c35f0f31068603d81a1170a01ec0fec35f174507ae21482ab09661a0425781ea834301f40a885f9005217043038609032a038404b81a083df0d7c68d41a18a1e144428681a103de4c0c5af41ef8032005c34241a18a26068497f84f713c90686288850d260627ca0cac019002e144c288850d032a0684493892b1246107421482ab09661a040f5c58b0501068600c92ff09ee24720cac0190a26143c286893125fe24820a8c3bf00f601f4226866b02a2300422687e5005233742b080190bda2e14289850f032a07a43a4874b03421eec38c8cc500f2495c1ba41e7887233420a8c3bf089a4ce203ec15100f601f41df41bf8ade4b0a0cac835037e2e1204fc7530fa901f65be8bfb013e065463883a500f906564138c1d18c22df404f838f18ce06540f38c750bda1d2c38c856f0342316c0f5859306560da20f3c82708060edc1a88c628343168c00b85130a2214342fc80290c0e18240d0842915ba0fdc56341a18a1e14340d184b325fe2b8a0cacc1d037e318204fc56f0066027c6388c1d18c206fc41387490ea21eec3d0836f065a319c2198441085e31b204fc19518c215d48c9833508662ef404f87fe832b114c280415180f60efc079801901922df44138c4303422fec0a88c67183a31840df87510f4220cc63886bf17e231d41a981fd18c5054628981ef071e01f660e8c6080f701ec1df88270432093a03dc21b00fa0864288850d02a21fb401481950e021b5c3f2873f037e079c3a487bb00f6173c94d91470516236c15d84dc85171fb4014821b2256497c40b41958fda00a410d8409080644ac8a388f10e1a42420a8c0df0f321b5c1df821b07c2)) (q (ReplayFast.packedGroup 6 0x27c04b815282a3144c28689e9164a025c491414d816201e402185110a1a079c0a689df13e6219400981a106560ddc1dc857313da054493e850b055505360f3800d013e05340fe80e118e2053c5de41fd80f2027c02183a50026068465a8377040d079e0068079013e144c28689e9164a26340f383a502122f8a0fcc14f18e1054e070800d17790536006809f029a054c5f141e7801a01e419485130a1a12bc2378b4883cb02c403c809f0a1e143459d838f074e077e68f83b701130d44680400d83be022400681e50026010c04f8079071e0e9c68f86b90a110796044850d1096077e0ef8089001a010c288850d08d6119400984bf09821b8c0b792191669077e044800d0086143c28681df08d6004c59d41df8a1e14340448b5900f206561958b3a8113003405880790086143c039846b08ca163c009819507ee09e40708089130e257459e90c903ce0a8c57940898a2218140988089166d0656006804300e611ac00985130a2206540988b20832b0034021807308d6004c289850f1645004e03c809f071e0e94689400f871e07ba006c073001e00340d080b10086143c2868465002606540f281df076e120424186e302de130c59d41df8162003c00681a100861194009819503ca077a0f3ca410daa05741af883683cb144c28781e5076e2c8c098c8b30db604c20f2c4810592120a0cac0790a2210bc59b895d245a02262c785111602038452086d52696051c1af86028027003c00681a10a22143400981951669004e007800d034202c4289850f00260fdc38888b31645004e007800d034202c4289850d164a0edc5178296801b003c05880430ae6168c0a8801308ca022400c801703ca12f40068169076e14a415041e580f2027c288850d032a0cd459a4195803202c404f85130a220fdc13940898086168c2b44013808602c42d181510ae6003c0448625085a2fb40ca84b90976059421483b910de457494880130a95022602180b10b4602240a8c5730d5a18242e6408980f202c4021800f03ce0ee404481e50b4615cc0a886bb0d4a059421441518162010c2d1857302a1079e2d185730b06054621885cc8113168c05880430ae60fdc1fc927d002e1c1c35288690581003e058804308d62e7c00783b701120fdc0a881f90d72168c93e4151813e01e41d380b109ba10dc67981511a790226021846b00f20794058800f076e010c5cf9356801f010c2358b9f001e4d5c0f3400f801e0a84058400f816202240d185230a42003c1f741f9884201e20f3c0790a2614445a3832b16410796288850d166a0cac5aa41df8a26143459241a180f2027c1d383a51a8906562328625117d05461a980788163093c03c409598260684603407980f6337403c809f012a02c4671843319ae1f94021851106b232fc02c8151198a0e4c1b781a10f562f243a98465007e3344037841303b2302460041518b460edc29c81f905420de42c388b302631b6415f40b18b66054204ac07919ae1f9404f8359197e025460080330162338c0988cc50726079c0a78073179104c638b843521a902c60218c010fca042c1d48369076e14ec29c90e7185615240ef92e90ea21f4c0588ca50c961aa41ed409586b232fc03c87e5013e144c64d81310f961f343dd8719012a338c2af8371198a14ec29c8c2b0af607941b98592812b1f94085805919ae010c2b980950d761ab435283fb02ca161428a82c10a360edc23d8595198a1d0466840958fca0654304809482631f941ac8cbf02a204c4304819482a3027c03c815119ad04c61ac8cbf00f204c404f4195813619b2098ccd70fca010c287850d012a1a3435d86ad194a16140a983b703fa13d204ac0430ae62fc47838cc524d232f41c9851e80f3027c02185130a1e0db467185730d720cb46628079012a227c66d80290b2a326c1ba87a90f82192c02185110a1a10cc235849f02622f2204ac36d19c6027c3f28043073a15cc1d085a118c2038466e86090c0e0d6465f804b03b22fd45c68cd1086611ac0ca8bc9012a1054600927b03650e863f28cdd0032005c3048043073a0d6465f83a111190db604f836d065b1f94196838d876e01641e64369998a10ac1b4436d998a10ac60083698a260dc43dd87f10f561d4c39586d502ba058c366856b25d2272c19090e0865b32fc140c35919b909ce4f38b21012e247a0fec3931989079e1b790c524cd06d61d480e082a3338c1d482808163143c28681530d2e13d204fc1fd00f7324c021c0b123e6027c0f3807b174e02c402183bf086606d45cc845b173a05445c7810317120d645d141b5813e079c0da8b71077e143c2228b74836b027c03d81e7174e02c41df81b51732185c139843308d24cb45ce87b70d2220143618ba284e74bdc05841e797f2010a0dac115016105461c893208163010c5fc809f03f901161b687a519d9010e1df80b108a220ac04f86c9016201141df8439008612aa058c045013e1b241df80b10fca0544255932d0f7e1d4c8da846910561ffc36b4151808a027c36480b1103a1f92058c045077e01ec3278567013e1b2436b803b01620cb43d18753036902c60a884ab071a173c93585530161054601d841681630e342e7808307be035c06e800301f2217a022c3bf00f6193c3c38427008a1f941d193290fa21e7c4a886d6808b1e1c213807b0c9e0efc04f86c9008a) (ReplayFast.packedGroup 6 0xcd4017813f121a4cbc32a816902ee04ac160806f0e1e050460e8409161609f64658286827f0db43bb832f06b62e049788335027e0b04386870f0282307420480e301b6000c134c0f916160596465885e82831c341ad8335005e03bc1b8827c827f0db41ad8335005e1b6c0a084ef027e03bc0b2933f096905961ad86db02820d24277413f827e0d220a0c6db06da1ddc197835b066a00bc1b7813f11d601ac539924f11ce09a40188238827f1f8407180db0006019407c83970762050409f809d02c90dbe3bb832f08b60d6c077933706de0dc699f88e886df1ddc197845b266e03bc1ad8335005e09f600b827d21290db63bb832f17024bc41b6845b183a1ce21b6c77723e60cba1adc777065e00bc23080a0866b1ddc197835b0bb20cd400c8017005e02842bb8a4e86d3360c0188df086b71c2c19c860a86a737bc0188d80869b35e40188de8867f00dc0198d6b06b2358a19cc777183a0cba19ac6530e16176c1608c1d25e50cbe4bf8d770062379a144c289027107560ea80e0865b0cbc59383dd12350c1e158800285fb42ec2d7845485b3324c19c839f008247cc19c83350006019423182fd069a05dc0b482d885fb0ce4001804102ca0cb418380d701ba1fdc17e86aa86730cfc60e91f308660d4c3ac833886a70cd41e7934111d10cfe60e82fa867304e44098eaf203a40640908037047e14dc5b94335866a2fe41964335866a0284196932700820594927853f06720164111802d10c61acc05d828501ba0bd4881433982ca4cfc13ec34904f90cd6919832d983a0892193c0e102410c466348850824304847cc8c93115104860fc800302423824748856f08a2076415784a30e9e4b0c3f38f9324963362090c95506223a447ca8565064e3e640908f4f2496202c3a98a62824304845104327866e2882188ca2106223e6421c81151f250c462198772860f0ff43fb42c9a5b20d6c1b08fea858f1a6455842bf90be035c05b42aba2120c4436e8988852f28b44de825f1db10a2e0e48748850703845538ac3060e2af2098c4f702610a064b8829b04f3125456f42738e06208a134ca051b31096e7ca838701c1093e72d85b11bda04e419f8e548447493c29e9268839b48b4945883d098103960729071087241f20e1d0831bae36b4070847910820ea483e833920ee375c019908103661d4439b931d0b62070c1418ffc83873e6484185f51bae00cc1ac904f0eba07c478b81718afe08fa08cc03d0449016e38585df22e2081c00c80170e1645c40dc805b0e1645c400c8017093209c202dc5df25d61c2c8b88019002e14f42a386530e4e321c521811900b6088c1508523058e05c410182b3039a43e202dc5df25d6006400b81c314c215649b082b10a0a4814259805a82331c2c00c80170a8e45c452188eb0e1645c400c80170a8e14f46438a430bbe4bac11182a107fe05ac36081190565088e2a4822284930d7c7b3423f83d215941344223a40a451c11f81c70565081e2e08019002e070c975870b0b8e096a0fec9710b6e25ca0f7c2e50aad06d633581fd1c3e4cac70081ef1aba388c10381b51c4d07be1038e231716387c71383a303dd081e60e8e1f03fb0d7c712417382e63af20fcc6330cd507be0708e008387070c4f741eb8cc600d431f864510f1079e6c280e083cb1a9c35782c083bf03cc8c141a18bd2458a0cac01918f5058e438844b1c050576385832682a71b8c32a851482a31acc13e414d9d1a3e247c38e0510b63e0a091cd571be20e546f5411b81c2232207fc0ff0f9102c60ad88dc813f080c47340958356124406d80e3110e0922044c021023501f600c801710dd01ee113812310f101e60f9805709ad00360068746808b00343904043801a1c8a01ac6b10d520b02009c0130fda021a009c0030c0e09c41ce8019002e170444688c7148607c4410858c801f0abc111400d8026093c00685350026003c1af8cfc8027003c0068043002648cc65f4013801a01ec29a87e4801f0d4403d8280801b00341a88078801b003c058800d00f20d7c1c68cfc801b003403c801306be2f9a009c079051601f40098079013e143c28883a5029e27644ee813113b5004e006803500f1003e0068079001e004c01ac44f088e2f8a009c09f001e004c044836f0f761e6c006807912a202545d8400f80fa003c27c84f70992003403c809f01120e3c070835f006a113c5de4035813e01e41c780e100fa02c401a80430c661b543698513008a2c7c59885fd07ee2cba044c1ef00f1003e04f8079001e01f4058807914821b54289850f02ba058c36680e116460fdc1fc8b3d122e0d7c88b407d80f2143c2868089032a143c286808916b2143c286808900f2027c59d83a500fa05440a6407d8162143c286851301122d441db851116be01e4021807d08ba4d5a0a8c0890086143c2868b3b192e004a0a6c50f0a1a144c04481e516a102262868abf034205340588079013e010c288850d071e0e9c04b80890bda006427081511256054c0ef408981620a8404f8079074e0534058804303ce0ddc1db8cdb0111079e04f800f00f106860a680b100f2010c28985110a1a277c4f989e910ca0cac4f6845d0c924d5c9a183ab076e11620a9c5dd0ae618242e081ea829b01e404f850d029a06840a9833513bd068604f801900f2143419a891882a7027c04b80e103f2)))) (q (q (ReplayFast.packedGroup 6 0x40541c1900a835b3a8401641ab89da334c17291ec833f27844d94183879e0dc20a0c5a5028103fe22e80fe830300640c1417d8e360a320b6c6530cd902be1eb80ae82a70a9c0b640b98a9a02e201bc037000500ee343803a8287191c139412f8dfe0c32093c5c308350496070824081db250c16040b5a2d202d2057c4d9015d03ae38d88a0817314f42d440b79332200a053c4e323f501d603a89b68107455433340818812048203ac0730511017e0a98666809f16dc18d40398006002c01c829f172e037403280d7016e21d201cc0a300160a7c00181f301be019400c801f007a017c01c8215269e01d40eb817d009d01d6001800b053e2e5c01e8065005a037406b81fa8073000c005829f172e00f4032802d01ba035c0fd80df0006002c14f801f03e6260c02f803d172e01940eb853d216200e410d8019053e30ec549826907ce25e41c385f5198d00e62a3853d00320a7c10f80391e0d017e001800b053e2e5c01e8065005a07cc06e80df01ae006400f80b90556071c1e4804f048e178c932805f116e21ac10f405f853e2f6c176404f853e07cc0318b9704320854549826907ce204c4eb8121070e0c0c2fa82012099007e01e808307be035c03280df01ba00dc5cb81f3005a1fdc00f89b3217601fc17a812703fd007e4c1801f117a091a00fc01f0a8e153c1e3881f0381007e016837d14024cfc092805e8017000c01e800b01060f7c06b806501be037401b804f078a007a027c08301f221d42a685530a8a0dfc85884bb030228cc192403781ba06ac15f401f80160f7c0418003009e07c475e80df10c2076403f803702420d84118819f1f463c947758f511f36383c91b85990c3e1d2400f87b71f0a01d421991f325f100de005808307be000c027886103e23af403f80c903b2038404083e7006e0d847ed8e1b1dee3cb42b58cb10452213a01bc00b07be000c02781f10102218406481d9014e0d8407083e7006e42140758f18806f038401b814b069e0e64195874920aa1edc03a403781c20f9c01b8e651bf603ae2b582291a1100de01b81ad0e9a1dbc13282291e3a3c0c2b5923325863c7a053c0e100160f7c0018083009e07c475e808107ce218403f801903b20d846ff8f491e8e22ec3a482c50f6e1cd424a8c368103002c04183df01be000c027886103e23af403f80811e8a3d0c7708dfd0bea15fc01b823e8103002c1ef80df0006020c02781f110c23af403f808103b2067c05390731e2641fc72c861f0ad6166465887490f6e007c825843b00e9029e00583df01be000c041804f03e2218475e807f010207642b281af00160f7c06f8003009e21840f88749014e396c0e48df8814f1d243db87550aca002c1ef80030106013c0f88ebd01be218406481d9014e3c54504907516f241345eb8074814f03a43a687f30ede1d243db87710bea16640e4885504ce16e4788822d0df6187430f80ed056e30dc075843323e63bfa040ce191f9a3bd47e78f2b006e0a2c3eb407f842a253203acc37174a11dc2508bb924d1013e06f8b8b0591002e63d8003007a019406f804f025e23cc00583332186151403a400b81be002c51080df01c20204053807f04b5029e00c8340809f002c02740819a523faa03fc5d120d60e0c820404f81be47a400c804f0fda12d412d404f81be0c92005c00b18f6037c192800318f6037c02782851ec2019406b80df11e604bc06e803d014621d407c818e809f000c63d800b06be019406f80dd009e23cc097803d01ba019406b80a301be218436e8a2122ee31bc04080f900fe21d2040c18f00ff131424e84e0809f019484681f3025e018c14283c900fe453a005c03d24e600f4199804f0016000c06f808106b20d840908ff101c217d40f8839117b208fc824803708d2391a040c0df00ca430c2a2803d0666029c111404f865e013c00c80df23d21fb41ac84b52099013e9388c8a8017000c0ec800b065e0cd495687ed0102411c7fc8f4103e23e44787866f009e08a4728803702850cd606f87ed06c2417a005c00b065f1acc8618545007a0ccc111805901be029e4798074801716cc01e800b06ce0204053860d23d212d41ac90448017000c63d80df00163fd41ab8fee8017002c0ec81f1141a298c3a481c91e160d5c78242d5889e06d2143c2a3152909a61a1896483d72f1c344837e82ef101c84a812082a307ac23641418b5e079a09fc23f071500ee10582d4806704fc01d80331b7104fe2638eb48247038c1e2406f814217842f2889c805f01bc3bb832f005e1c7c335406f8eee0cbc037812321ce493a037c777065e47cc927864900de050419a84091156026c091c33f069a0d641a9406f82820f3c19c806f066a1ddc197829f0a86000c1fc91f3249e07640f884330c92089423882dd0992054407081770a6204fc1a9812306b20e341a6413f806635646b48d6b1ada15fc30b813e82ef00dc1a983690bea210a0a8c239006e00c46b94141867201bc19a8777065e00bc077833302820f6499b852d0e1a45dc27b8467065a01ac86a837b014226b453988e68283050423380a102a24d041b88165813643bc242822282a3005c1a4815082831c7c238413f8bea11d2037c3350eee0cbc0178b8106da01bc3ae8059056201ac488813f01b203ba09fcc1d01c6036c134412b81f20592037c36d0eee0cbc1ad8b8125e2) (q (ReplayFast.packedGroup 6 0x37c07183f923224cbc4888847263a42ec0018067216247cc219802f009a03cc03080e1011200641ac80930bea09e40c040938002392c76188571f75022623e80011cca261485b4061847205341ac8f9b1f4a3e8c42d8e92800f037c001802f2446013407981a90af2018400383850d09018606d8122800f000c0179223009a019403380df01b6038c1d980f30352232c176802d01f2137c00393491365013606d80e300060f140d4802f00ca019c0268227040a00b407c806108e60272030c0e301b606a4001806700ca0134102802d01f2037c1e2802f23e623bc23883b3046a1adc02f404d809a036c071800301e606a4017806700324a2c03080f910be115c10680890af2340a044d0b123e6211c29e88ef094e28cc2a84061809a4a2c06d80e30006037c07983c50ec600bc0338007216247cc29f88ef04260a84030846c800f00642398e6115722b5c003848710020442026c1a90006019403380db01c6221c1208209016500be00180db01c600bc0448a7702da06a40328019009a0abc0fd8c6900a2217c0458457025a0d2c2a8404d800600bc0448a77012a324c03280df012604347b8804d0d1e230a086c0df000600bc0448a77012a324c03280e1021a14e4347850901f904360b681a90006488c04a808901be036c071848d0caa09f2049c0df01b6038c044802f182a000c53b9223012a324c0328019000e2b5c55c822703ae256c3318665009a25a412a849d092a0c8c58783f90a521a3c2f58526809b3dc429c8110805f05b40d48003244602540448c9300ca019c0ec80df01b6038c00c84330c9201341fc91910e1a172c85d846b0d82046c44a84890cda124415781c51cfa00bc465827705da00b44298863056a039c4608f7117de038480f84870e921d443b8873701261cd4321810d04de125430f8aad07862b6a049c295012608c208dc003009a488c0b68089192601942a3820b0d1e05f2026c6410c9205b40d481c118d201348a9811b113905f617683bc823706a4001806500ce00642a8820d035a49a2026c04d0382000c911811b02fa071c4ad8003012a0224649863301be00640e5858b044a1884549826905ba3dc40bc82ad0c8505f60019223178205f418c411b838231a40b681a900060064750885f011606f42c58550809b0704219816d012a324c06f811b19e20c54936804c8237324c00181d90235070606f808919260064001816d1076071404a86650cc606a491188cb09a601bc15041bd8a3a0a820bec2af03960c420b6c8f5012b0064044857301e6004c0018065012a05b40be8f0703ae256a0b6c0890032227a04ac019011215cc5f8800300262e5c079806701be195c20882990c4e0252044c63f0112000c009870302da0862044c0e301b6037c001806700ca0f1432386450c7e470458588150766088417486a90d7a4a2c5d4814901fa022407c8e7e8357080c344419d83c640cc2288e3a832f004c112418183fa25920bcc9b5126e0a8c4d8414b92de04244e04141838244440de413f8936259205cc141044102767308006810b47dc0bb401b8336006c56a405ba46a2ae2026c66b2656267201ac097035500a601a82ec804b19ac009c23d002600fc00c92028027307400980870479004e11e8019002e081c3048607183a103c446857b000607c402d85c90bda076400988c7055e09c41a4833910a2021486a91ef00b20ad487b8717013a11dc05c80290302013410b8025027e0f52026c433009a08fc1ea845d02963c0c8148e411e7648dc1148c408297052c3a4875b0f6e05e47e28c3720c505e61c791351b110136219838b08ba3edc7378e811d323acc75b82290de62042014c003047a17b40ec80290c5e164c3f7875303660d7c7454025840e08f4138845d0992004c19c8019002e12642bd863300060ac402d83cf086617242f6829f0b6605e420f8197009a00a45cd88a30c5e08041af8024809b09341338253012e2aa40268aae82f30a0c3458a37047e1ba204ec34725fe0daa042c003047a006400b82710932181c42882b1002617042e4809d02f209cc150819d0a3a021410e4273847a4bfc0988bc080b7016c11e4267849a094c4da41c7838e481209fc23d002617b419c813e840f08f41338607040d099e11e9193010d09961f4832c849309247b6425b80e628b40da424185d245120b1c87102c63dda118c35f1fb508be478849511a108b66cf80931f9d070e887818709a208ba058c3d30162238a01cc0d701ba21d407c80388347006418f87a682071b6c37186eb0cc2077c03c4049853e002c58e86ee805308f40148c1d1f3a3de40248c1d1ef200a47ce8447111d01261d281951b3100a660e80290206048402483f125d5040e60e86b900523de40ca8d99020610c4219888e8207023c19483a507360e9c0908fa3005222643038f8f1f3a0f6c0d184b307ee141207dced303860482000cfa7211608b4845824104b6000c07180db00ce01940648edd0462378c8458bdd0ea21ca43a487b706be410c081906f13960e4c858859b23e642242a084770866116c84390c9186e03ec000425ba1160d7c1ac90430d664162118d08b046229a402c824186b24162118d08b01be08b61b09082843717544664219972e2292100c35f140a1acc6c7419b833641a4001404f830a025c02741ff97ae29620e0c4430802) (ReplayFast.packedGroup 6 0x48ba003cb670101001600384088003002c0028007003a004c000863100be26b2000c01d002601a4001800100162c2c03081f100ca001c877800501b642ec2d7808b02e626cc9288839099e019c28482ff10e5019e0458b83033e03540bf4001800e000402f91f3249e019c4748ccf0509019e927853f23e6002c00e80131616000c030800700ce43bc0cc934d224e115c98e845b1072040202fc003001600740098b0b00c2022c42f81f1000e43bc3b68173136647cc85d82cd084a073498e852e803b01a4335400b80d219ac49d80dd00d20004003800b236a493c050853d0a8a4bb443a801d0305002e002829f0016017c0004069800a001c6498a2080bf3a4c1ae8e8a80bb09b489e86de809b11ac08b40479ba60d7c01ccdd31b720d646e280010d6500de04b8088805b061c16f830a80530324132401d803a3a841a540198032005c00981b8803f004c0a8831c800b0004003801f003200140268c1d064a018c92880d8800b007c585800101c20f441f283e70a86001c001806500ce0064110800503aa42c42bb934125e202845a992fb267e0a14465859b025226ca002c01f00020384003800300ca019c877836106aa28e400290550666219c2cd401f8a86000407083e700322acc00c800101c20f9c4b8800101c20f9c26680dd005a02ec1e2801912aa000407083e7144601940038039003e036401492df017a0b640ee4029800203841f38019034646d46d2832b1bcd007e06e802d017600644aa800101c20f9c51180a310be03e403280a5000e007c8f488f3031e091200fc0a30032255400080e107ce288c016803701ba085402382ed0176217c07c8065003e19a417680bb014a001c1e58029140216ac1ed805c8053001c05d83cb05da03741da802900bb1c0c02f404790be02ec0039265110e07ac3f5402d800203841e883e700322b32000c0df000e00b44aa8047006601740778c1d23e6493c219855d0aee01a422d8087203e1d3c3a587e70e32000403b90791cae41f403f8b7a80ef0ea44068dd68003001c4aa8047006603bc927855d183a47cc034845b010e407c3a787e7269a15dc2198dd50002396c83d814f04f6073c3468076810f35f476883a91d9901a6003803300d23b3c1ac81651d7d01a60038033183a493c29f80b50aee15748f98433008e03bc4aa901f0e9e1f9c03485b1049e395430b883f0c6a08b4346823680d31d2c38c874f0fce001c034907520e641dc31c807f84f616dc4124069800e06fc07d405d805a001c01990c30a8a157429e91b5086648cc05187ed12aa011c06e800301ae24ec01b885f024200e407380f91d9e31446f68ed3034a3b2c1ac808708ea3afc250857f044630a44a4805d1ce500b619480df00d200f406e800301ae24ec051809500fe069c0f8802d01f2007a03fc32912aa01a404a80e3014600dc00381210006032475e807f03e60a7c0058ecf1ce61cbc7418ed101a2215204ac0e3000e000c0728517012a07ca072c0e31276001c0d380390a2d038e0518037000e004c079895b13060c92034c329000e01a400980e280d3001c19483250006256c03483b3000e43bc1948063128a0f04928835f1ba628e41d2810308fe27ac83c4069800e0ca41af806881c70d7c51c40df800e0c9a06dc00703ce001c51040c385da030c09c40b3a0422ae204ec5b7136d024e4a686e0810f1d5c2ce841880ef22241c4405d827a120486484830cba05bc184404780662554023833700ee4c7408a9337021e004c97892fb09862f7c147907d00ba3b3203bc3370cd5017607288ce809301dc8fa8bd28067021c817832502420274024809318de004c7f2805d0182085c8038eb50ac600cc025822703da0c0c0d7874d0ede098410b8013060607b41548cbd0576127430a40938092027405981210026079c04981f102e502ce04e8325205e01246dc80c10126089c0908fe505363ad41318301152501261928049104102760598121013a31bc049832501b607c493b8b69062e037c110821f011e0b9c55189c315da0a9457440df864a016409080e3200e046467a80f70522124a06dc0930602048404e8c6f206207648178eff01b63ce406f80e389aa08540f340df864a0164024811900d5036e95e80d183921daa04ec01301260c940f99277128a0274059c04911ce048204ec2bb05ce434a049c32500960482024c325012631a402481690126027400181f324ee06ec03180dd02420a14059822101720b3494440b38006024c0f98063050a162c5cb80191345027602480dd0066048475a800303b240bc0d9874d0ede032411381a110aa077c81840938092037401981211d6a40bc009883b18de05c477f404980063ad40248093012b0a7c0054049a05e3ad400c81211b722f948778bdd05f20c94031895b009a01245da9030812701945cb803881130f5c068402f815a095c2eb4007805e037c003866b00c3004c110404d8026256a003c0db01c60f1400391f3000600bc911804d01e606a406f80db01c60184095847080c3037c001802f0cd60ecc06d80e3055e09d4003808900ce42c429e9223009a211c03085390465018600388470992037c001802f0cd60ecc06d80e3055e09d416e808900ce42c41948019014220ec31b829f2446013407983cf0aa20d8c8608061024a210c32185b70dee0b442994089805e))) (q (q (ReplayFast.packedGroup 6 0xbe323924c8043126c05a40178c8e493400b83db0c8e01cc000802d01c619e401040178c8a191c19886471a2e0004016807301c64a9c01040018c7e191400b802f00021a9c35e87032656014c06582c10caa016c02c8b6c805f000435386bd0e0600bc160809b00c900be00086b90d7a18fc3228647014601cc09c802f09f201d41988140805f00b424b814a800300b424d86450c7e000403e803b00f61324035897112de00bc4ab403b8c7e1914000807d00f6028c27c803b126e01ac06f897112ce259407c896c80771af4895863f0c8a000403e807b014602f401d803f138626e41f18078807700b4247805d0c7e1914000807d00f602f427c86eb0d7a191c08482df015e02fc02f80710076020205fc6450c7e028c37586bd0c8e2b1c01d8a9a815f13e400086eb0d7a18fc32286471576051c01dcd3b01fe0324258803a80bf00dc057872d15b62b943d781d11a75017627c86450c7e00040518647137a2abc02e8aa9136a02bc03b405d80021bac35e863f028e2c0407f848509621552000c6bd0d4e0f6c38486a70e061af4000864501cd000635387030582195401680bf0002122c08f40018d4e1c0c1608655132a191406883db0dbe00b431f8647028e13e435c84c9068a4cac8c7800102f2017402f80bd102a049c062885c80bf03641f680cf0e5a42ac3e18793081a317c33d405b8a2a2db2016c02d0c8e006c31f86450e0626ec0438aab00b60b7416f8a9d01ce028c03e8025158a2b5c06e86c70992017c1158ab915a603e63bc803681cf1b7c16087050416034202fcad5010e028c03d807d07b2296456b912d0b11016e323801b00b603ac06e405b8c8e26ec00d805b15722aac56b91890f2a1cc404383ed019d016e016863f0c8a01f41ed8344805b191c00d867f0cfa26ec0438a9d1556039c56a805f15ae037437f802d0f2a1cf428c82df0266016a073c64700362aac4dd867f153a0b7c33e8ad3010e134432680e715ad017e32286470e06065435286e50dc64bfc55c833100bd00b64dd802d153903b630a806e802f006400b4037830a00da036c06d1265039e00c92f2814f006428140a581c203b201cc3eb014d00ce01c91b5006501e6029812080a3014c192402580a20092036c06d0085014602885c30ae6004c0734051803215cc2e685a100861c34918929100a2004c31d8079000501460098051008501b600983168087000c00980431a9e298400c8007014a127405a40438086004c0ba81f318d201b4335857300320c9491887fa80870064002403d85ee02b4021401587d20f9c02640018002005200bc0170079001e000800681ef005c33440858002021207ac00104b503ce000817681e3000414b40ef80020e7a04fc001013d031e00080c681db00040e940eb802e28a2058c0010161039e00b81da81cb000407a40e380020d2206fc0010f3901b600b806c81bb00042fb40db8002107a06cc00111ed035e00b889c81ab005c44d40d1802e2252065c0171125032600b8a34817b000447340bb800249c205ac00111a1029600088da8147005c3a140998002435204ac00118b1024e000882c8117000441440898002235a043c0011201020600088f880ff00044854077800223ea038c001120501be000890680d700044694069800223b2033c0011249015e00088fe809b00044844041800223f201fc00111bd008e0008904802f000400b4015836a1a8c22582d5254e18947f4801500464a5c189403d8e16032a00fc25f04ba26840ad85ed019224e400f89d1092a273c01e849b139900f6386922902d603c200fc25f093a24e2008c00118f5003e00886490c82003c03e803e801f007c02a800e803f0134020803d000201c486690d5002e015c009866307b64974124801f0289015e00090db197a25147b8400f807e00443238649009a01040008071219a1c341a48017001e436c0288cbd0cda44f411791ef128a22540be82111de1003e01f804d008200f400080710e1a0d2486a801303e20f6c007925d044218dc0708099012500fe0088001002e01bc2014011809a010401f800100e200440858c6903e2015c7b890cd00d6100a02bc6e50dd643341778f7100d207fc4de82531459004600880558032102a008c04d0022000403890cd0e1a0d2486a805300aa464402b806700d620ec0aa8cbd115d01ae90288e680cf000403890d506921c34026801100a601548c88057008200f4033829d0cda004c088813f1571019e02680411ee1015e1dd857d01da1b7c1ed82fd048e01e202ac053009a010401e803f0022000486a8071002e05ac291805502c62ae45d582f1128e01b42de40558a461c340708055076e0a7407e80130cd90156866829700d1014e0008402809b000438690d500d6016402980570a460b6c03380130cc601341ed91d3096e0c3c161404d8002015c2918017009a1924320806f00fa254a026c0010692019c03882af23de004c035805700aa01346498059121a4a9c0008071219a005c7b88069052e183c51488b505f501a619d835106be3922033c00104a201aa02bc00121aa4ab4649800100d6015402c890d00ae01c4866834921aa07cc00986631ee21c342948167002e052418780670c4a4a9c32480cb01d608ba033c113245a05f2032c2d916d9018600086b280bf079414980fc803b006432d400b8032) (ReplayFast.packedGroup 6 0x8617380448037004c027802f00120c040f783050006017c00bc06d053e47e406c4015802600fc0298087009e00bc0048043003a00840a1800b05ba008c0e183808027005400b80130016013c00480430042050c16e824b0c99005600d8015009e004c00588310f2a1cc401787c6802b0054009805f0016013c017800914be231452b401b802a00240c9804f005e0a7c00d86d10baa297c0158a570b6e07e4013402b802a00ac004401b802a004c02f80090326013c00d8a5f1162295a00dc011009d005e00a801300be00240c98053009e29642ea801715b222c455c40178026002c029804f0012008416e89bb00361932009c0130012005c1758d2a802f00b402780090086087c0fa9129002e1da2016c013002a007452f401380060054004804f0dfa00bc15d82dd05ce00b443b887b12ae269c52984e70266004c08282b8805b0ac4027802d04ae17543b483ad047500b60278009002f1f7c00b91208057138c52b4015802a00ac00bc4c909d2005c125402b8016013c12f80068037014c027800900864c6c27284d115b200b4569401580860024027801b0016193416e91210fc61e5c00a802b026e002c0278935025e0b8200dca61003500ae00e804f0012002c019864c802b006c02790bd0016097c00a401b803600ac54a801d0036002402791210fc61e5c4d880430016097c3268c5f05ba04dc543402b8036257c00d89b10012013c890801b00c6220443f87db0e76064c98d800b23ce0aec54382dd0056041400940638fc61e5c3ee90ab0012064c027802f142209744af817b025e441c054800b151a479c2f48a87048e2ddc4d8401b8012013c89087e30f2e00bc00d800b04be193437682a300c6211416e804f008600ec10f85b704062a62031c2dd004225ca00dc01b00c600740278a2504ba271400482d71585018e00d804f0086018c4cf825d013a00ea031c01b23ce0024027822700a600bc02180631426097401d85b71531018e89087db0fd21cec3ec878303261bf433a8c270d3e1e2415e82e321d644ec5e9826b24b61d8200dc05300360ac4834816b0e1e1b048488062802744843ed873b0326004c083802a80c70cf40044053892e0022027c009093a0162022c2bb000500661748018807b025c025401980da087a004c009053e006401e8b6915d500f600c89c1157e014c0378c1f009e296c8f38aa08033018c00340098006002400c82b100c500660048053005e01bc00c800b0dfe20c44b08c3101a6023c565815f02c202b452d807b240a00f43088aa1036e065c0fa8a9105ba09fa00cc2b1001303bc021800900320d7c01490011d520114280403385ba0082017c3f3001e010200fc06b00fe06342db821a802300440c580ad04ae1754003819b00161bfc1f9832101a60b4c14f81b7197a07cc24a8a1c8023095c002c00700020094041803a80030044019852318aa00cc008802f00024cbc417804d01ee0f3c00f802f0336001403384950111007e8f9801e80670094019402f804a13f40194011804a00440778099260a14948f98001012200bc1b08a38812304840f380b906fd021604185b7050d00f68a3803c802b184401e400f801e005200fc00f003d020e007818080fb003c56b407b801e021203cc00f144501de00780f080eb003c140406d801e027a032c00f0149018e00780ec80c3003c549405f801e02f202ec00f1385016e0078a5c80b3003c4b84055801e2b7a029c00f15d101460078aec809b003c029404b801e2b02024c00f15c9011e007804c808b003c57585b715d1001e0078006807b003c079403b9f4600ec03083591f0d00ee7bd835f1f4500de03f806f007e1e24040403380022242017c0e10165006616a8008801f00640ae8d2100aa003c050400982ea3d5c1648ea71fd600947f6899d009607cc29d80631fc60ebc004853519e100262cb81e90012498a00ec2eb0041002e64a801d075e002c01782c709ee00ca017c077136a00741d7802500162acc5538033012e00bc55a84ed0b6e013c6ee8a970176025406a8604803b2aa403b8005156a002c55989b5003a2a9a005c96303ee258c95a87110016015405386670bb2035a00ecc1f009e0072019c077155e2acc5538aa9127e1ed439987b10f8a1cec1b28025136a061404b84d9026a00dc0ac8677017a0b7409b402f800a01da00eca9723ee2952009c4e722421f6c3f4873b0fb21e0c3f183f50df20bcc34f82bd0266309c33a878901221a7430c811d007a00cc0224005803a25941f48011002600043bf8005008e025c0e740138052004c00e80010e0600bc8f98073000200ec4b2801107d2011c0ce8097127900ee0398013000215c43818969041e3984291932f018d00160758004806702ac0244029800219aa00fc0010e063984167819d252e0b2c09d8d0f0009007601280010e06020c00e80eb000e13f400f8495093600a4568401f803e126c55c402f89fa020a014c00500024cba00fc3e902420076000801d017a007c24e802f01da000499780c100a20ca4070802900a6025c9828032805f0094000803b01d9007e24e802f01d602c424a805900021dfc00f89f480b30094000803b8ae21dfc31e402f93a203ac12f89fc805b050c55c40218002078200bc67d00d9000600b8c690002005c31f864500fa01ec016864700e60c1c017802102c5)) (q (ReplayFast.packedGroup 4 0x2fa40af803500b900160178003000e000400288310f261fe44b0800d012e00244e2400d8006001441887950e6200bc3e3830114ae2594032894102a50026017800304b20032002c2a70006096400240038012000a006c5b70bfd002600480070336002c035818d008e00bc000807f004a01042db803f01b613b460c80b7002601a400680230b5a13dc85780d91ffd004e003819b00be011c000807f008216dc005806b031a19cc426808d103203640ab861100ad0036003819b00be0024000807700e603d400b80c280130a7c003819b001601ac000807f001a00fc66987950f16004c15984950011004e14f80070336002c000807f001a00fc669878f0fd2036c023802f055e0104276801f109a2bd40348023010213dc4a581aa801b01ac24d8086801301c4003800100fe04c486482430045001e0038013002a01fc006800b007e006c0044015802a0a7c01440158032003600e80210013004c03f804f005e002401f8bf30fb21e0c2738189002a024c04586fd010219d401b813305c606c42cc82b9007216d42f7800d00620af430d929301d21c943b891a50e890066009804f005e0024005801900fe0c1401f40198016004c027802f0012010c00c803f01020b7c69980e5008100560048013007e013c017801500fe0a94040801b0016) (ReplayFast.packedGroup 3 0xe00040cd800a8003003c00380010012003452f800315860014512825f005e00944e2809712c200ec09080850c220132007c00900060044007800314ae2eec4d3400f804a000c004825f005e00ec09085b7009a26dc8fb9147153207d433a8784801b00440014009800e0004028800500f20c04001805900ba0b940068009001e01846698795092a1cf402a81310092136c09a92350095003e1578074801b001c000805100ba0b9400186fb0602016c02f80ad007a0332004c49b00f900160018191000e0004002805100961bec0078059054e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25873 : (runProg 6 (evenMask 217) (s25873,get4 s25873 0) p25873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [18, 36] [30] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25873 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R Z7685 u116 116),(R u1 Z3 1)⟩,⟨(R Z1048 u22 22),(R (R Z5208 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6195 u82 82),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2883,(R Z7083 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4371 u26 26) u90 90),(R Z7831 u116 116),(R u65 Z226 65)⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6410,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7192 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,(R (R Z4819 u26 26) u90 90),Z455,Z455⟩,⟨Z1606,(R Z5719 u102 102),Z1606,Z1606⟩,⟨(R (R Z2396 u78 78) u102 102),Z6595,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3274 63),Z7358,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5021 u76 76) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,Z6058,Z1923,Z1923⟩,⟨(R u49 Z2610 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,(R Z7532 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7734,(R u65 Z27 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5231 u26 26) u90 90),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2113,Z6242,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z7112,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4478 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1399,(R (R Z5528 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2295,Z6467,Z2295,Z2295⟩,⟨Z3202,(R Z7221 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z518 15),Z4878,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5790 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2494,Z6624,Z2494,Z2494⟩,⟨Z3327,(R Z7400 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1940,(R Z6090 u116 116),Z1940,Z1940⟩,⟨(R u113 Z2731 113),Z6970,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R Z7563 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4088 u76 76) u102 102),(R Z7766 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1168,Z5288,Z1168,Z1168⟩,⟨Z2144,Z6292,Z2144,Z2144⟩,⟨(R u124 Z2994 124),(R Z7134 u116 116),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4662,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1478,Z1478⟩,⟨Z2343,Z6536,Z2343,Z2343⟩,⟨Z3224,(R (R Z7262 u82 82) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4916 u76 76) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R Z5811 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2527 113),(R Z6690 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z7466,Z3460,Z3460⟩⟩,⟨⟨Z940,(R (R (R Z5111 u26 26) u78 78) u90 90),Z940,Z940⟩,⟨Z2015,Z6118,Z2015,Z2015⟩,⟨(R u86 Z2783 86),Z7000,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3729,Z7606,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4154 u78 78) u102 102),Z7802,(R u65 Z129 65)⟩,⟨(R Z1203 u22 22),(R Z5445 u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2170,(R Z6363 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3063 127),Z7162,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z394,(R Z4757 u78 78),Z394,Z394⟩,⟨Z1504,(R (R Z5576 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2361,Z6562,Z2361,Z2361⟩,⟨(R u127 Z3252 127),Z7300,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5857,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2543 49),Z6891,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3522,(R (R Z7509 u88 88) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z975,(R (R Z5162 u78 78) u102 102),Z975,Z975⟩,⟨Z2039,Z6154,Z2039,Z2039⟩,⟨(R u127 Z2846 127),(R Z7035 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,Z7643,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R Z7694 u116 116),(R u1 Z7 1)⟩,⟨(R u86 Z1057 86),Z5214,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6204 u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2899,(R Z7088 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4394 u26 26) u90 90),Z7851,(R u65 Z238 65)⟩,⟨Z1362,(R (R Z5510 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,(R (R Z4823 u26 26) u90 90),Z472,Z472⟩,⟨Z1629,(R Z5724 u102 102),Z1629,Z1629⟩,⟨(R (R Z2400 u78 78) u102 102),Z6603,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3294 127),(R Z7367 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5025 u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1928,Z6067,Z1928,Z1928⟩,⟨(R u113 Z2635 113),(R Z6943 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3596,(R Z7538 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3993 u26 26) u90 90),(R Z7745 u116 116),(R u65 Z31 65)⟩,⟨Z1130,Z5247,Z1130,Z1130⟩,⟨Z2130,Z6254,Z2130,Z2130⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R Z4518 u102 102),Z300,Z300⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5534 u26 26) u90 90),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2318,Z6500,Z2318,Z2318⟩,⟨Z3210,(R (R Z7235 u82 82) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4889,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1712,(R Z5796 u102 102),Z1712,Z1712⟩,⟨(R Z2503 u108 108),Z6640,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3378,Z7413,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,Z6096,Z1944,Z1944⟩,⟨(R u113 Z2739 113),Z6980,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7588,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u76 76),Z7778,Z88⟩,⟨(R Z1180 u88 88),Z5295,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2148 44),Z6310,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z3005 124),(R Z7142 u116 116),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z353,Z4698,Z353,Z353⟩,⟨Z1483,(R (R Z5561 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2348,Z6542,Z2348,Z2348⟩,⟨(R u63 Z3232 63),(R (R Z7269 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R (R (R Z4923 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨(R Z1814 u100 100),Z5819,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2531 113),Z6698,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7486 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z951,(R Z5123 u78 78),Z951,Z951⟩,⟨Z2027,Z6131,Z2027,Z2027⟩,⟨(R u86 Z2794 86),Z7009,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3741,Z7612,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z4194,Z7813,(R (R u68 Z188 68) u76 76)⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2180,(R Z6372 u88 88),Z2180,Z2180⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7172,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4780,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1535 86),(R (R Z5581 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2365,Z6567,Z2365,Z2365⟩,⟨(R u127 Z3256 127),(R Z7313 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1879,Z5915,Z1879,Z1879⟩,⟨(R u49 Z2547 49),Z6895,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R Z7514 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z983,(R Z5168 u78 78),Z983,Z983⟩,⟨(R u36 Z2043 36),Z6162,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2852 127),(R Z7044 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,Z7648,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7705,(R u65 Z19 65)⟩,⟨Z1064,(R (R Z5222 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2096,(R Z6212 u82 82),Z2096,Z2096⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7093 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z249,(R (R Z4410 u26 26) u90 90),Z249,Z249⟩,⟨Z1375,(R (R Z5517 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6426,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3194,(R (R Z7208 u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4856,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1653 u88 88),Z5734,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6614,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),Z7377,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z5039 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,Z6072,Z1932,Z1932⟩,⟨(R u36 Z2666 36),(R Z6950 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,(R Z7544 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,Z7752,(R u1 Z40 1)⟩,⟨Z1136,Z5264,Z1136,Z1136⟩,⟨Z2135,Z6261,Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4598 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u124 Z1438 124),(R (R Z5538 u26 26) u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2328,Z6510,Z2328,Z2328⟩,⟨Z3216,(R Z7248 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u44 Z581 44),Z4894,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5801 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),Z6648,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,Z7434,Z3397,Z3397⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5102 u26 26) u78 78) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1998,(R Z6103 u82 82),Z1998,Z1998⟩,⟨Z2750,(R Z6989 u116 116),Z2750,Z2750⟩,⟨Z3682,(R Z7594 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4112 u76 76),(R Z7784 u116 116),(R Z113 u4 4)⟩,⟨Z1189,(R (R Z5418 u26 26) u90 90),Z1189,Z1189⟩,⟨(R u44 Z2152 44),Z6334,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7150,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z377,(R Z4736 u76 76),Z377,Z377⟩,⟨Z1493,(R (R Z5566 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2352,Z6547,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z7276 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4931 u76 76),Z690,Z690⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5828,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2535 113),(R Z6707 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R (R Z7498 u88 88) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z965,(R Z5144 u78 78),Z965,Z965⟩,⟨(R u36 Z2031 36),Z6136,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2811 63),Z7018,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3746,Z7617,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4230,Z7819,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1273,(R Z5475 u102 102),Z1273,Z1273⟩,⟨(R Z2185 u108 108),(R Z6387 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3124,(R Z7180 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4807,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2370,Z6576,Z2370,Z2370⟩,⟨(R u127 Z3260 127),Z7322,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,Z6031,Z1894,Z1894⟩,⟨(R u49 Z2551 49),(R Z6901 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,(R Z7522 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5178 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u36 Z2048 36),(R Z6170 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2866,(R Z7051 u82 82),Z2866,Z2866⟩,⟨Z3810,Z7653,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7715 u116 116),(R u65 Z23 65)⟩,⟨(R u86 Z1112 86),(R (R Z5227 u26 26) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2108,(R Z6226 u82 82),Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z7100,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4438,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1390,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6446,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3198,(R Z7217 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4872 u102 102),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7385 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z793 79),(R Z5051 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1936,Z6079,Z1936,Z1936⟩,⟨(R u49 Z2707 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z7551 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4054 u76 76),Z7758,(R u1 Z44 1)⟩,⟨Z1153,(R Z5279 u102 102),Z1153,Z1153⟩,⟨(R u44 Z2139 44),Z6272,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2989 u26 26) u60 60),Z7129,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z334 79),Z4634,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1464,Z1464⟩,⟨Z2338,Z6526,Z2338,Z2338⟩,⟨Z3220,(R Z7253 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4910 u76 76) u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),(R Z5806 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2518 49),Z6660,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7446,Z3451,Z3451⟩⟩,⟨⟨Z922,(R (R (R Z5107 u26 26) u78 78) u90 90),Z922,Z922⟩,⟨Z2006,Z6112,Z2006,Z2006⟩,⟨(R Z2775 u22 22),Z6994,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3701,Z7601,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4134 u26 26) u78 78) u90 90),Z7796,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1199,(R (R Z5424 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2156,(R Z6354 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z7155 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,(R Z4747 u76 76),Z383,Z383⟩,⟨Z1497,(R (R Z5571 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2357,Z6556,Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4955 u76 76),Z695,Z695⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5843,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2539 113),Z6885,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3510,(R Z7504 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z970,(R (R Z5158 u78 78) u102 102),Z970,Z970⟩,⟨(R u36 Z2035 36),Z6142,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2834 127),(R Z7024 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,Z7629,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4314 u26 26) u90 90),(R Z7827 u116 116),(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),Z5485,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2191 44),(R Z6396 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4814 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5681,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2377,Z6588,Z2377,Z2377⟩,⟨(R u63 Z3267 63),Z7331,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5006 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),Z6042,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6908 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3560,(R (R Z7528 u88 88) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z1038,(R Z5183 u78 78),Z1038,Z1038⟩,⟨Z2065,(R (R Z6178 u82 82) u88 88),Z2065,Z2065⟩,⟨Z2877,Z7061,Z2877,Z2877⟩,⟨Z3823,Z7665,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7688,(R u1 Z4 1)⟩,⟨(R u86 Z1051 86),Z5210,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6200 u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2884,(R Z7085 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4374 u26 26) u90 90),Z7832,(R u65 Z227 65)⟩,⟨Z1344,Z5499,Z1344,Z1344⟩,⟨(R Z2237 u108 108),Z6412,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7195 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z4820 u26 26) u90 90),Z459,Z459⟩,⟨Z1617,(R Z5720 u102 102),Z1617,Z1617⟩,⟨(R Z2397 u78 78),Z6596,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7359 u116 116),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5022 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1925,Z6062,Z1925,Z1925⟩,⟨(R u113 Z2632 113),(R Z6915 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7533 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7738 u116 116),(R u65 Z28 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5232 u26 26) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2115,Z6244,Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z7114,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4482,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1400,(R (R Z5529 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2300,Z6494,Z2300,Z2300⟩,⟨Z3203,(R (R Z7224 u82 82) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z531 15),Z4879,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5791 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2495,Z6627,Z2495,Z2495⟩,⟨Z3345,(R Z7404 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R Z6091 u116 116),Z1941,Z1941⟩,⟨(R u113 Z2732 113),Z6972,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,(R (R Z7564 u88 88) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u76 76),Z7768,(R u65 Z66 65)⟩,⟨(R Z1176 u88 88),Z5289,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R Z6295 u88 88),Z2145,Z2145⟩,⟨Z2997,Z7135,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z344 79),Z4682,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1479,Z1479⟩,⟨Z2344,Z6538,Z2344,Z2344⟩,⟨Z3225,(R Z7263 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4917 u76 76) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1810,(R Z5813 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2528 113),(R Z6691 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,(R Z7471 u116 116),Z3464,Z3464⟩⟩,⟨⟨Z948,(R (R (R Z5112 u26 26) u78 78) u90 90),Z948,Z948⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨(R u86 Z2788 86),Z7001,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3733,Z7608,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u78 78),(R Z7805 u116 116),(R u65 Z130 65)⟩,⟨(R Z1204 u22 22),(R Z5455 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2171,(R Z6367 u88 88),Z2171,Z2171⟩,⟨(R u124 Z3101 124),Z7169,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z397 68),(R Z4765 u78 78),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1510,(R (R Z5577 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2362,Z6563,Z2362,Z2362⟩,⟨(R u127 Z3253 127),(R Z7308 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u49 Z2544 49),Z6892,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R Z7510 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z977,(R (R Z5164 u78 78) u102 102),Z977,Z977⟩,⟨Z2040,Z6155,Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z7036,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,Z7644,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3849,Z7695,(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),Z5215,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,(R Z6207 u82 82),Z2083,Z2083⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7089 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4400 u26 26) u90 90),(R Z7852 u116 116),(R u65 Z239 65)⟩,⟨Z1366,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1366,Z1366⟩,⟨(R u44 Z2243 44),Z6420,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3175,(R (R Z7205 u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4825 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1630,Z5728,Z1630,Z1630⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7370,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5026 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,Z6068,Z1929,Z1929⟩,⟨(R u113 Z2636 113),(R Z6947 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7539 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3994 u26 26) u90 90),Z7746,(R u65 Z32 65)⟩,⟨Z1132,(R Z5259 u102 102),Z1132,Z1132⟩,⟨Z2131,Z6255,Z2131,Z2131⟩,⟨(R u113 Z2953 113),Z7119,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4538,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1425,(R (R Z5535 u26 26) u90 90),Z1425,Z1425⟩,⟨Z2319,Z6502,Z2319,Z2319⟩,⟨Z3212,(R Z7238 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z556 79),Z4890,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1723 36),(R Z5797 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2504,(R Z6642 u116 116),Z2504,Z2504⟩,⟨Z3380,Z7416,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5093 u78 78) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1945,Z6098,Z1945,Z1945⟩,⟨(R u113 Z2743 113),Z6982,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,Z7589,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4104 u76 76),(R Z7779 u116 116),(R u1 Z100 1)⟩,⟨Z1181,Z5299,Z1181,Z1181⟩,⟨(R u44 Z2149 44),Z6312,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3016 u90 90),Z7143,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z369,Z4710,Z369,Z369⟩,⟨Z1490,(R (R Z5562 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2349,Z6543,Z2349,Z2349⟩,⟨(R u63 Z3234 63),(R Z7272 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z683,(R Z4926 u76 76),Z683,Z683⟩,⟨(R Z1815 u100 100),Z5823,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2532 113),Z6700,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R Z7490 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z952,(R (R Z5139 u78 78) u102 102),Z952,Z952⟩,⟨Z2028,Z6132,Z2028,Z2028⟩,⟨(R u86 Z2797 86),Z7012,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3742,Z7614,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4198 u26 26) u90 90),(R Z7815 u116 116),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1248,Z5460,Z1248,Z1248⟩,⟨Z2181,(R Z6375 u88 88),Z2181,Z2181⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R (R Z7174 u82 82) u88 88),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4781,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1541 86),(R (R Z5583 u26 26) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2366,Z6568,Z2366,Z2366⟩,⟨(R u127 Z3257 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z5918,Z1885,Z1885⟩,⟨(R u49 Z2548 49),(R Z6898 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3545,(R Z7515 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z985,(R Z5173 u78 78),Z985,Z985⟩,⟨Z2044,Z6163,Z2044,Z2044⟩,⟨Z2855,(R Z7045 u82 82),Z2855,Z2855⟩,⟨Z3794,(R Z7649 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7709 u116 116),(R u65 Z20 65)⟩,⟨Z1075,(R (R Z5223 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2104,(R Z6219 u82 82),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7094 u88 88),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z256,(R (R Z4418 u26 26) u90 90),Z256,Z256⟩,⟨Z1381,(R (R Z5518 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z6434,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4868 u102 102),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1654 u88 88),Z5735,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6615,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7380 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5044 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,Z6075,Z1933,Z1933⟩,⟨(R Z2669 u60 60),(R Z6951 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3617,(R Z7546 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4034,Z7753,(R u1 Z41 1)⟩,⟨Z1141,Z5265,Z1141,Z1141⟩,⟨Z2136,Z6263,Z2136,Z2136⟩,⟨Z2965,(R Z7125 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4606 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5539 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,Z6518,Z2329,Z2329⟩,⟨Z3217,(R Z7249 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4898,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5802 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),Z6650,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z7440,Z3399,Z3399⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5103 u26 26) u78 78) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2001,(R Z6104 u82 82),Z2001,Z2001⟩,⟨Z2753,Z6990,Z2753,Z2753⟩,⟨Z3686,Z7595,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4118 u76 76),(R Z7791 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1190,(R (R Z5419 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2153,Z6342,Z2153,Z2153⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7151,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z378 u4 4),(R (R (R Z4737 u26 26) u76 76) u90 90),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1494,(R (R Z5567 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2353,Z6548,Z2353,Z2353⟩,⟨(R u63 Z3239 63),(R Z7277 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z4933 u76 76),Z691,Z691⟩,⟨(R u36 Z1821 36),Z5832,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2536 113),Z6710,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R Z7499 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z966,(R Z5145 u78 78),Z966,Z966⟩,⟨Z2032,Z6138,Z2032,Z2032⟩,⟨(R u63 Z2814 63),(R Z7019 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3747,(R Z7620 u116 116),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4238,(R Z7820 u116 116),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1274,(R Z5476 u102 102),Z1274,Z1274⟩,⟨(R Z2186 u108 108),(R Z6388 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7181 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4809,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5620 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2371,Z6579,Z2371,Z2371⟩,⟨(R u127 Z3261 127),Z7324,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z6034 u82 82),Z1896,Z1896⟩,⟨(R u113 Z2572 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3555,(R Z7523 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5179 u78 78),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2049 36),(R Z6172 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,(R Z7052 u82 82),Z2871,Z2871⟩,⟨Z3813,(R Z7657 u116 116),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,Z7716,(R u65 Z24 65)⟩,⟨(R u86 Z1122 86),(R (R Z5228 u26 26) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2109,(R Z6227 u82 82),Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R Z7104 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u22 22),Z4454,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1392,(R (R Z5524 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6455,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3199,(R Z7218 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z512,(R Z4873 u102 102),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5747,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7392 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z794 79),(R Z5053 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨(R u49 Z2713 49),(R Z6957 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3632,(R (R Z7554 u88 88) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u76 76),(R Z7763 u116 116),(R u1 Z45 1)⟩,⟨Z1154,(R Z5280 u102 102),Z1154,Z1154⟩,⟨(R u44 Z2140 44),Z6280,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2990 u26 26),Z7130,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4638,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1465,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1465,Z1465⟩,⟨Z2339,Z6530,Z2339,Z2339⟩,⟨Z3221,(R (R Z7254 u82 82) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4913 u76 76) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5807 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z6662 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7450 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z934,(R (R (R Z5108 u26 26) u78 78) u90 90),Z934,Z934⟩,⟨Z2007,(R Z6114 u88 88),Z2007,Z2007⟩,⟨(R Z2776 u22 22),Z6997,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3703,Z7603,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u78 78),Z7799,(R u65 Z126 65)⟩,⟨Z1200,(R (R Z5427 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2167,(R Z6355 u88 88),Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z7156,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u68 Z386 68),(R Z4748 u76 76),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1499,(R (R Z5572 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2358,(R Z6558 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4962 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5847,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2540 113),(R Z6887 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7505 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z971,(R (R Z5159 u78 78) u102 102),Z971,Z971⟩,⟨(R u36 Z2036 36),Z6143,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2837 127),(R Z7031 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R Z7630 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4315 u26 26) u90 90),Z7828,(R u1 Z213 1)⟩,⟨(R Z1286 u90 90),Z5488,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R Z6398 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7186 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4815 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5694,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2380,(R Z6590 u116 116),Z2380,Z2380⟩,⟨(R u63 Z3268 63),(R Z7340 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5008 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R Z6046 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,(R Z6909 u82 82),Z2594,Z2594⟩,⟨Z3575,(R Z7529 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5186 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2066,(R (R Z6179 u82 82) u88 88),Z2066,Z2066⟩,⟨Z2878,(R Z7065 u116 116),Z2878,Z2878⟩,⟨Z3827,(R Z7670 u116 116),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,Z7689,(R u1 Z5 1)⟩,⟨(R u86 Z1052 86),Z5211,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2080 u102 102),(R Z6202 u82 82),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2885,(R Z7086 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4378 u26 26) u90 90),(R Z7840 u116 116),(R u65 Z232 65)⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6414,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z460,(R (R Z4821 u26 26) u90 90),Z460,Z460⟩,⟨Z1627,(R Z5721 u102 102),Z1627,Z1627⟩,⟨(R (R Z2398 u78 78) u102 102),Z6599,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3292 127),Z7362,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5023 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1926,Z6063,Z1926,Z1926⟩,⟨(R u113 Z2633 113),(R Z6918 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R (R Z7536 u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u76 76),Z7741,(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5234 u26 26) u90 90),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2116,Z6246,Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R Z7115 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4498,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1402,(R (R Z5531 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2303,Z6495,Z2303,Z2303⟩,⟨Z3208,(R Z7226 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z4883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),Z6631,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3372,(R (R Z7408 u88 88) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z6094,Z1942,Z1942⟩,⟨(R u113 Z2733 113),Z6974,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R (R Z7565 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4096 u76 76),Z7769,(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),Z5292,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,Z6298,Z2146,Z2146⟩,⟨(R u124 Z3002 124),Z7136,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4690,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R (R Z5559 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2345,Z6539,Z2345,Z2345⟩,⟨Z3226,(R Z7265 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z676,(R (R Z4920 u76 76) u78 78),Z676,Z676⟩,⟨(R Z1812 u100 100),(R Z5815 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z7472,Z3465,Z3465⟩⟩,⟨⟨Z949,(R (R (R Z5114 u26 26) u78 78) u90 90),Z949,Z949⟩,⟨Z2024,Z6128,Z2024,Z2024⟩,⟨Z2790,Z7002,Z2790,Z2790⟩,⟨Z3735,(R Z7609 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4174 u78 78),Z7806,(R u68 Z173 68)⟩,⟨(R Z1205 u22 22),Z5456,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2172,(R Z6368 u88 88),Z2172,Z2172⟩,⟨(R u124 Z3110 124),(R Z7170 u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4769,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1516,(R (R Z5578 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2363,Z6564,Z2363,Z2363⟩,⟨(R u127 Z3254 127),(R Z7309 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,Z5865,Z1873,Z1873⟩,⟨(R u49 Z2545 49),Z6893,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R Z7511 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z979,(R Z5165 u78 78),Z979,Z979⟩,⟨(R u36 Z2041 36),Z6156,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2849 127),(R (R Z7039 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z7645,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7698,(R u1 Z12 1)⟩,⟨(R u86 Z1059 86),Z5218,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2084,(R Z6210 u82 82),Z2084,Z2084⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7091 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z244,(R (R Z4402 u26 26) u90 90),Z244,Z244⟩,⟨Z1369,(R (R Z5513 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6422,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3177,(R (R Z7206 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z484 u26 26),Z4853,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1631,Z5729,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6607,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7374 u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5032 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,Z6070,Z1930,Z1930⟩,⟨(R Z2645 u116 116),(R Z6948 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3614,(R Z7542 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3995 u26 26) u90 90),Z7750,(R u65 Z34 65)⟩,⟨Z1133,Z5261,Z1133,Z1133⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨(R u113 Z2955 113),Z7120,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4542,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 Z1427 124),(R (R Z5536 u26 26) u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2326,Z6506,Z2326,Z2326⟩,⟨Z3214,(R Z7240 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z557 79),Z4891,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1737,(R Z5798 u102 102),Z1737,Z1737⟩,⟨(R Z2505 u108 108),(R Z6643 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3392,(R Z7420 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5098 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1948,Z6099,Z1948,Z1948⟩,⟨(R u113 Z2744 113),Z6984,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7590,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4108 u76 76),Z7780,(R u1 Z102 1)⟩,⟨Z1187,Z5303,Z1187,Z1187⟩,⟨(R u44 Z2150 44),Z6316,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3036 63),Z7144,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z374 u4 4),Z4718,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1491,(R (R Z5563 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2350,Z6544,Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R Z7274 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R (R Z4928 u76 76) u102 102),Z688,Z688⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨(R u113 Z2533 113),(R Z6703 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R Z7491 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z961,(R Z5141 u78 78),Z961,Z961⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R Z2800 u102 102),(R Z7013 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3743,(R Z7615 u116 116),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4210,(R Z7816 u116 116),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1259 u26 26),Z5461,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2182,(R Z6379 u88 88),Z2182,Z2182⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z7176 u82 82),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4799 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5585 u26 26) u90 90),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2368,Z6572,Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z7318 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,Z5951,Z1892,Z1892⟩,⟨(R u49 Z2549 49),Z6899,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3546,(R (R Z7519 u88 88) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z988,(R Z5174 u78 78),Z988,Z988⟩,⟨Z2046,Z6164,Z2046,Z2046⟩,⟨Z2859,(R Z7046 u82 82),Z2859,Z2859⟩,⟨Z3797,Z7650,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7710,(R u65 Z21 65)⟩,⟨(R u86 Z1110 86),(R (R Z5224 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2105,(R Z6220 u82 82),Z2105,Z2105⟩,⟨Z2912,Z7098,Z2912,Z2912⟩⟩,⟨⟨Z260,Z4426,Z260,Z260⟩,⟨Z1388,(R (R Z5520 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6436,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3196,(R (R Z7213 u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4870 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1656 u88 88),Z5739,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6616,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z7381,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5047 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,Z6076,Z1934,Z1934⟩,⟨Z2700,(R Z6952 u88 88),Z2700,Z2700⟩,⟨Z3618,(R (R Z7549 u88 88) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,Z7755,(R u1 Z42 1)⟩,⟨Z1142,Z5267,Z1142,Z1142⟩,⟨(R u44 Z2137 44),Z6264,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2986 u60 60),Z7126,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4610 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R (R Z5541 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2330,Z6519,Z2330,Z2330⟩,⟨Z3218,(R Z7250 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4906 u76 76) u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5803 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2514 49),Z6651,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z7443,Z3417,Z3417⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5104 u26 26) u78 78) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,Z6106,Z2002,Z2002⟩,⟨Z2764,Z6992,Z2764,Z2764⟩,⟨Z3688,Z7596,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4120 u76 76),(R Z7794 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,(R (R Z5420 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2154,Z6346,Z2154,Z2154⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7152,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z379 u4 4),(R Z4740 u76 76),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1495,(R (R Z5568 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2355,Z6554,Z2355,Z2355⟩,⟨(R u63 Z3244 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,(R Z4934 u76 76),Z693,Z693⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5839,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2537 113),Z6711,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z7500 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z967,(R Z5147 u78 78),Z967,Z967⟩,⟨Z2033,Z6139,Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z7020,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3749,Z7622,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z194,Z4242,Z7821,Z194⟩,⟨(R Z1282 u90 90),(R Z5477 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2188 u108 108),(R (R Z6391 u88 88) u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7182 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2372,Z6580,Z2372,Z2372⟩,⟨(R u127 Z3263 127),Z7325,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4982 u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z6035 u82 82),Z1897,Z1897⟩,⟨(R u113 Z2573 113),(R Z6906 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3557,(R Z7524 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z1023,(R Z5180 u78 78),Z1023,Z1023⟩,⟨Z2050,(R Z6174 u82 82),Z2050,Z2050⟩,⟨Z2872,(R Z7054 u88 88),Z2872,Z2872⟩,⟨Z3814,Z7660,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7717,(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5229 u26 26) u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2110,(R Z6230 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2930 49),Z7106,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z271 u22 22),Z4458,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1393,(R (R Z5525 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6460,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3200,(R Z7219 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z513 15),Z4876,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z6622,Z2454,Z2454⟩,⟨Z3324,(R Z7395 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5058 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1938,Z6087,Z1938,Z1938⟩,⟨(R u49 Z2719 49),Z6961,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R (R Z7561 u88 88) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4078 u76 76),Z7764,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1155,(R Z5281 u102 102),Z1155,Z1155⟩,⟨Z2141,(R Z6282 u116 116),Z2141,Z2141⟩,⟨(R (R Z2991 u26 26) u60 60),Z7131,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4652,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1470,Z1470⟩,⟨Z2340,Z6534,Z2340,Z2340⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4914 u76 76) u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),(R Z5808 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2525 113),(R Z6663 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩,⟨⟨Z935,(R (R (R Z5109 u26 26) u78 78) u90 90),Z935,Z935⟩,⟨Z2009,(R Z6115 u88 88),Z2009,Z2009⟩,⟨(R Z2778 u22 22),(R Z6998 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3704,Z7604,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4142 u78 78),(R Z7800 u116 116),(R u65 Z127 65)⟩,⟨Z1201,(R (R Z5428 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2168,(R Z6358 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z7157,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4753 u78 78),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1500,(R (R Z5573 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2359,(R Z6559 u116 116),Z2359,Z2359⟩,⟨(R u127 Z3250 127),(R Z7292 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4963 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1830 36),Z5849,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2541,Z6889,Z2541,Z2541⟩,⟨Z3519,(R Z7506 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z972,(R (R Z5160 u78 78) u102 102),Z972,Z972⟩,⟨(R u36 Z2037 36),Z6146,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2840 127),Z7032,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7631 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4327,Z7829,(R u65 Z221 65)⟩,⟨Z1287,Z5490,Z1287,Z1287⟩,⟨Z2230,(R Z6399 u88 88),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z7187 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5717 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2386,(R Z6591 u116 116),Z2386,Z2386⟩,⟨(R u63 Z3272 63),Z7354,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5009 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z6047 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6910 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7530 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5187 u78 78),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2076,(R Z6190 u82 82),Z2076,Z2076⟩,⟨Z2881,Z7075,Z2881,Z2881⟩,⟨Z3829,Z7672,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,Z7690,(R u1 Z6 1)⟩,⟨(R u86 Z1053 86),(R Z5213 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2081 u100 100),(R Z6203 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2888,(R Z7087 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4386 u26 26) u90 90) u102 102),Z7842,(R u65 Z237 65)⟩,⟨Z1356,(R (R Z5509 u26 26) u90 90),Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z6416,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z470,(R (R Z4822 u26 26) u90 90),Z470,Z470⟩,⟨Z1628,(R Z5722 u102 102),Z1628,Z1628⟩,⟨(R (R Z2399 u78 78) u102 102),Z6600,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3293 127),Z7363,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5024 u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1927,Z6064,Z1927,Z1927⟩,⟨(R u113 Z2634 113),(R Z6929 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R Z7537 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u78 78),Z7744,(R u65 Z30 65)⟩,⟨Z1129,(R Z5238 u102 102),Z1129,Z1129⟩,⟨Z2122,Z6248,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z7116,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4502,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1411,(R (R (R Z5533 u26 26) u90 90) u102 102),Z1411,Z1411⟩,⟨Z2304,Z6496,Z2304,Z2304⟩,⟨Z3209,(R Z7228 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4885,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5793 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),Z6639,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5088 u26 26) u78 78) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z6095,Z1943,Z1943⟩,⟨(R u113 Z2738 113),Z6978,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,(R Z7566 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u76 76),Z7774,(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),Z5294,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2147 44),Z6306,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z3003 124),Z7138,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z349,Z4694,Z349,Z349⟩,⟨Z1482,(R (R Z5560 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2347,Z6540,Z2347,Z2347⟩,⟨Z3227,(R Z7268 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z677,(R Z4922 u76 76),Z677,Z677⟩,⟨(R Z1813 u100 100),Z5817,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2530 113),Z6696,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z7476 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z950,(R Z5116 u78 78),Z950,Z950⟩,⟨Z2025,Z6130,Z2025,Z2025⟩,⟨(R u86 Z2792 86),(R Z7006 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3739,Z7611,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z4178 u78 78),(R Z7812 u116 116),(R u68 Z179 68)⟩,⟨(R Z1208 u22 22),Z5457,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2179,(R Z6371 u88 88),Z2179,Z2179⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R Z7171 u116 116),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨Z406,Z4773,Z406,Z406⟩,⟨(R u86 Z1528 86),(R (R Z5580 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2364,Z6566,Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R Z7310 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,Z5890,Z1874,Z1874⟩,⟨(R u49 Z2546 49),Z6894,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R Z7512 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z981,(R Z5166 u78 78),Z981,Z981⟩,⟨(R u36 Z2042 36),(R Z6159 u116 116),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2850 127),(R Z7043 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3771,Z7646,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7702 u116 116),(R u1 Z18 1)⟩,⟨Z1063,Z5219,Z1063,Z1063⟩,⟨Z2095,(R Z6211 u82 82),Z2095,Z2095⟩,⟨(R Z2909 u88 88),(R (R Z7092 u88 88) u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z247,(R (R Z4406 u26 26) u90 90),Z247,Z247⟩,⟨Z1370,(R (R Z5514 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u44 Z2246 44),Z6423,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3188,(R (R Z7207 u82 82) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4855,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1644,Z5732,Z1644,Z1644⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6608,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7375,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5033 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,Z6071,Z1931,Z1931⟩,⟨(R u36 Z2657 36),(R Z6949 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3615,(R (R Z7543 u88 88) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,(R Z4014 u102 102),(R Z7751 u116 116),Z35⟩,⟨Z1135,Z5262,Z1135,Z1135⟩,⟨Z2134,Z6260,Z2134,Z2134⟩,⟨(R u113 Z2956 113),Z7121,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4593 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 Z1429 124),(R (R Z5537 u26 26) u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2327,Z6507,Z2327,Z2327⟩,⟨Z3215,(R Z7241 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z562 u76 76),Z4893,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1758,(R Z5799 u102 102),Z1758,Z1758⟩,⟨(R u49 Z2509 49),Z6647,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5099 u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,(R Z6102 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6985,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7591,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4110 u76 76),Z7781,(R u1 Z104 1)⟩,⟨Z1188,Z5307,Z1188,Z1188⟩,⟨(R u44 Z2151 44),Z6323,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),(R Z7149 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z376 u4 4),(R (R Z4733 u76 76) u78 78),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1492,(R (R Z5565 u26 26) u90 90),Z1492,Z1492⟩,⟨Z2351,Z6546,Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R (R Z7275 u82 82) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R Z4930 u76 76),Z689,Z689⟩,⟨(R u36 Z1819 36),Z5827,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2534 113),(R Z6706 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R Z7494 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z964,(R Z5142 u78 78),Z964,Z964⟩,⟨Z2030,Z6135,Z2030,Z2030⟩,⟨Z2806,Z7014,Z2806,Z2806⟩,⟨Z3745,Z7616,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),(R Z4218 u102 102),Z7817,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1260 u26 26),Z5463,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u108 108),(R Z6380 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R Z7178 u82 82),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4802,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R Z5599 u102 102),Z1553,Z1553⟩,⟨Z2369,Z6575,Z2369,Z2369⟩,⟨(R u127 Z3259 127),Z7321,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,Z6030,Z1893,Z1893⟩,⟨(R u49 Z2550 49),Z6900,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R Z7520 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z995 u4 4),(R Z5177 u78 78),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u36 Z2047 36),Z6166,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2863,(R (R Z7050 u82 82) u116 116),Z2863,Z2863⟩,⟨Z3800,Z7652,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7714,(R u65 Z22 65)⟩,⟨(R u86 Z1111 86),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2107,(R (R Z6222 u82 82) u116 116),Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,(R Z4434 u102 102),Z262,Z262⟩,⟨Z1389,(R (R Z5521 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6442,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3197,(R (R Z7214 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4871 u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1657 u88 88),Z5740,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6617 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7382,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z792 79),(R Z5050 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨(R u49 Z2706 49),(R Z6955 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R Z7550 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4052 u76 76) u78 78),(R Z7756 u116 116),(R u1 Z43 1)⟩,⟨Z1151,(R Z5277 u102 102),Z1151,Z1151⟩,⟨(R u44 Z2138 44),Z6270,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2988 u26 26) u60 60),Z7128,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z331 79),Z4630,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,(R (R (R Z5551 u26 26) u90 90) u102 102),Z1452,Z1452⟩,⟨Z2331,(R Z6522 u116 116),Z2331,Z2331⟩,⟨Z3219,(R Z7251 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u100 100),(R Z5804 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2515 49),Z6659,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z7445,Z3418,Z3418⟩⟩,⟨⟨Z917,(R (R (R (R Z5106 u26 26) u78 78) u90 90) u102 102),Z917,Z917⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨Z2767,Z6993,Z2767,Z2767⟩,⟨Z3697,Z7599,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4122 u78 78),(R Z7795 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1192,Z1192⟩,⟨Z2155,(R Z6350 u88 88),Z2155,Z2155⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7154,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4744 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1496,(R (R Z5569 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2356,Z6555,Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R (R (R Z4952 u26 26) u76 76) u90 90),Z694,Z694⟩,⟨(R u36 Z1824 36),Z5840,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2538 113),(R Z6884 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z7502 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z969,(R (R Z5157 u78 78) u102 102),Z969,Z969⟩,⟨Z2034,Z6140,Z2034,Z2034⟩,⟨(R u63 Z2826 63),Z7021,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R Z7627 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4313 u26 26) u90 90),Z7822,(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),(R Z5478 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R Z6395 u88 88),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7184 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4813 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5659,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2375,Z6587,Z2375,Z2375⟩,⟨(R u63 Z3266 63),(R Z7329 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5003 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R u113 Z2575 113),(R Z6907 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3559,(R Z7527 u88 88),Z3559,Z3559⟩⟩,⟨⟨Z1037,(R Z5182 u78 78),Z1037,Z1037⟩,⟨Z2064,(R Z6175 u82 82),Z2064,Z2064⟩,⟨Z2875,Z7060,Z2875,Z2875⟩,⟨Z3817,(R Z7664 u116 116),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7730 u116 116),(R u65 Z26 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5230 u26 26) u90 90),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2112,(R Z6238 u88 88),Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4470,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1394,(R (R Z5526 u26 26) u90 90),Z1394,Z1394⟩,⟨(R (R u44 Z2265 44) u60 60),Z6464,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3201,(R Z7220 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z517 15),Z4877,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5789 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6623,Z2478,Z2478⟩,⟨Z3325,(R Z7396 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5059 u26 26) u78 78) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1939,Z6088,Z1939,Z1939⟩,⟨(R u113 Z2727 113),Z6964,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R Z7562 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4086 u76 76) u102 102),Z7765,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1167,(R Z5282 u102 102),Z1167,Z1167⟩,⟨Z2142,Z6290,Z2142,Z2142⟩,⟨(R u124 Z2992 124),Z7133,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4658,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,(R (R (R Z5555 u26 26) u90 90) u102 102),Z1471,Z1471⟩,⟨Z2342,Z6535,Z2342,Z2342⟩,⟨Z3223,(R Z7258 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4915 u76 76) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z5810 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2526 113),Z6667,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7465 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z939,(R (R (R Z5110 u26 26) u78 78) u90 90),Z939,Z939⟩,⟨Z2013,(R Z6116 u88 88),Z2013,Z2013⟩,⟨Z2781,Z6999,Z2781,Z2781⟩,⟨Z3706,Z7605,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u78 78),Z7801,(R u65 Z128 65)⟩,⟨Z1202,(R (R Z5430 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2169,(R Z6362 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u68 Z392 68),(R (R (R Z4754 u26 26) u78 78) u90 90),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1503,(R (R Z5574 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2360,(R Z6560 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3251 127),Z7299,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5853,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u49 Z2542 49),Z6890,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,(R Z7508 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z974,(R (R Z5161 u78 78) u102 102),Z974,Z974⟩,⟨Z2038,Z6148,Z2038,Z2038⟩,⟨(R u127 Z2841 127),(R Z7034 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,Z7632,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4369 u26 26) u90 90),(R Z7830 u116 116),(R u65 Z225 65)⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2235,Z6406,Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z7189 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4818 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5718 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2395 u102 102),(R Z6592 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3273 63),Z7355,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5011 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),Z6050,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2598 49),(R Z6913 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R Z7531 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5189 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6194 u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2882,(R Z7079 u116 116),Z2882,Z2882⟩,⟨Z3830,Z7683,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25873 ok25873)
