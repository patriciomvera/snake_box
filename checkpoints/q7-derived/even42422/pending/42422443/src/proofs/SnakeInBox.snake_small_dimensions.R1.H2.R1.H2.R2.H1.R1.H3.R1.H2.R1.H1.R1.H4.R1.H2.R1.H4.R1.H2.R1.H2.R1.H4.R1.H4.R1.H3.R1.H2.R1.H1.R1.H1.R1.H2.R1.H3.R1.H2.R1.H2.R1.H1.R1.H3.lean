import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s14684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855419045659984740416) (lf 57349) (lf 57349)) (node (lf 30240126951443) (lf 909828284765110320) (lf 30240126951443) (lf 30240126951443)) (lf 778331) (lf 3211625)) (node (node (lf 1310856) (lf 846767993437601804) (lf 1310856) (lf 1310856)) (lf 106115288719529) (lf 139104396091621) (lf 864793393975787578)) (node (node (lf 1319067) (lf 765693305882492948) (lf 1319067) (lf 1319067)) (lf 106115624272032) (lf 16712130743) (lf 8855220867485170778140)) (node (node (lf 57728185999397) (lf 8117396144929766834212) (lf 57728185999397) (lf 57728185999397)) (lf 8929206032956583854226) (lf 3326217) (lf 1008901980485484590))) (node (node (node (lf 1089541) (lf 9150666047623862812768) (lf 1089541) (lf 1089541)) (node (lf 64324987412517) (lf 111057654333488) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 3506557)) (node (node (lf 83418980840614172431630340) (lf 111055640854540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 9224227824150620029098) (lf 8855513644349823500462) (lf 837761893560287256)) (node (node (lf 6509830169) (lf 7453331363877431509012) (lf 6509830169) (lf 6509830169)) (lf 15503909063) (lf 16712122552) (lf 9298239962830412316700)) (node (node (lf 102816082649227) (lf 90166933454884) (lf 102816082649227) (lf 102816082649227)) (lf 134705007206597) (lf 3391797) (lf 9150512897748741242926))) (node (node (node (lf 13221798021) (lf 738665108900970504) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 8707709980683172020280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676933) (lf 837759151358033948)) (node (node (lf 14429905047) (lf 107757508788236) (lf 14429905047) (lf 14429905047)) (lf 68723839311925) (lf 16577896691) (lf 105557411659800)) (node (node (lf 2751766533) (lf 6936723459416915230756) (lf 2751766533) (lf 2751766533)) (lf 5436432397) (lf 114852675792889672121417788) (lf 8264979106917989695528)) (node (node (lf 4094042149) (lf 828753596270444582) (lf 4094042149) (lf 4094042149)) (lf 8120967193) (lf 3506497) (lf 1080963973643681844))) (node (node (node (lf 11476885643) (lf 738671705165299724) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 909834882237677636) (lf 35737953558569) (lf 35737953558569)) (lf 13282196222757368004648) (lf 927837191689322542)) (node (node (lf 1286173) (lf 6272631656766815633428) (lf 1286173) (lf 1286173)) (lf 516155) (lf 139104933028083) (lf 1117005965339246616)) (node (node (lf 6715398561535624495238) (lf 882795691481890852) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 100949364644900102929432590) (lf 1958111) (lf 8855392010868080934952)) (node (node (lf 855780147877691534) (lf 6936777505910978658346) (lf 855780147877691534) (lf 855780147877691534)) (lf 8389402717) (lf 3162451) (lf 8855446061760190873654)))) (node (node (node (node (lf 286739) (lf 9298167925027583557696) (lf 286739) (lf 286739)) (node (lf 102816619585683) (lf 1062950674377408560) (lf 102816619585683) (lf 102816619585683)) (lf 1827035) (lf 3457393)) (node (node (lf 10403094675) (lf 93461709930508) (lf 10403094675) (lf 10403094675)) (lf 105565532897448) (lf 138554573168874) (lf 1135026963804553306)) (node (node (lf 1826977) (lf 801722100888240148) (lf 1826977) (lf 1826977)) (lf 680003) (lf 16577650871) (lf 1080949679992504348)) (node (node (lf 57727649128457) (lf 7305757420083579682852) (lf 57727649128457) (lf 57727649128457)) (lf 6241820741) (lf 3440925) (lf 8855256906177794457646))) (node (node (node (lf 4630585349) (lf 1062942977796333610) (lf 4630585349) (lf 4630585349)) (node (lf 33538661720085) (lf 6979977264) (lf 33538661720085) (lf 33538661720085)) (lf 1990891) (lf 3539327)) (node (node (lf 954848892909928580) (lf 129749620228108) (lf 954848892909928580) (lf 954848892909928580)) (lf 1548349) (lf 62129722499121) (lf 963862685005709336)) (node (node (lf 15100813469) (lf 9002893894868871446548) (lf 15100813469) (lf 15100813469)) (lf 13289160840) (lf 8389615707) (lf 8264925063722461151272)) (node (node (lf 1053937981793255562) (lf 1062939679261524004) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 5839151175) (lf 3424567) (lf 9150539919346505515054))) (node (node (node (lf 11208302727) (lf 738665111048454152) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 909828285167910968) (lf 135802102669479) (lf 135802102669479)) (lf 15369543845) (lf 837761900606865448)) (node (node (lf 1946378259) (lf 1062960569982205964) (lf 1946378259) (lf 1946378259)) (lf 8389107765) (lf 16309182643) (lf 1080963973643681816)) (node (node (lf 125355601207458) (lf 747687705076613156) (lf 125355601207458) (lf 125355601207458)) (lf 6241787973) (lf 139104664527069) (lf 7822284270745919422504)) (node (node (lf 7315365937) (lf 846767994779959334) (lf 7315365937) (lf 7315365937)) (lf 121510733439179) (lf 3195205) (lf 1080969471201902644))) (node (node (node (lf 1171595) (lf 90163174998028) (lf 1171595) (lf 1171595)) (node (lf 66524279136297) (lf 1062957271447371844) (lf 66524279136297) (lf 66524279136297)) (lf 15906726091) (lf 1008913530592428078)) (node (node (lf 85837127663780156267462668) (lf 7231862348601457147924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1564859) (lf 139104933028053) (lf 1117024657037197336)) (node (node (lf 1384489) (lf 1062939679261065252) (lf 1384489) (lf 1384489)) (lf 6510223439) (lf 8658067569) (lf 9150548923247225389096)) (node (node (lf 3288719401) (lf 846770193803214890) (lf 3288719401) (lf 3288719401)) (lf 6241820701) (lf 3490139) (lf 8855446063959214129210)))) (node (node (node (node (lf 1204357) (lf 9150548944137946316878) (lf 1204357) (lf 1204357)) (node (lf 1089971177395601554) (lf 909834881834975280) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 106390194929471084095471648) (lf 3309941)) (node (node (lf 14161436819) (lf 93463857414156) (lf 14161436819) (lf 14161436819)) (lf 136352328261800) (lf 16175194347) (lf 1117024662070427760)) (node (node (lf 1237135) (lf 7305712375291212873748) (lf 1237135) (lf 1237135)) (lf 1728707) (lf 8121131113) (lf 9297996768450533867548)) (node (node (lf 101716168335497) (lf 8707709969688055742500) (lf 101716168335497) (lf 101716168335497)) (lf 5704818709) (lf 3359007) (lf 9150422825756193669166))) (node (node (node (lf 2483200005) (lf 738665108095467528) (lf 2483200005) (lf 2483200005)) (node (lf 93089501971846011145191444) (lf 134148204068912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1876069) (lf 117658683621400)) (node (node (lf 116558702747780) (lf 1062950674377408524) (lf 116558702747780) (lf 116558702747780)) (lf 68723839311931) (lf 16175186156) (lf 1134999473395925016)) (node (node (lf 319523) (lf 1098959680724140052) (lf 319523) (lf 319523)) (lf 7181393995) (lf 16980599019) (lf 864783491727261736)) (node (node (lf 3288686605) (lf 6936741474914936373286) (lf 3288686605) (lf 3288686605)) (lf 6510272597) (lf 3391803) (lf 9150566940944269787182))) (node (node (node (lf 11208417415) (lf 765686706665242632) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 9003074058645175894072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 1080956280485314600)) (node (node (lf 6107389979) (lf 129749620490252) (lf 6107389979) (lf 6107389979)) (lf 139101174472891) (lf 68727597867093) (lf 963875879145439256)) (node (node (lf 30239724216359) (lf 6936741473815424745508) (lf 30239724216359) (lf 30239724216359)) (lf 7315529741) (lf 1139548161054703804) (lf 9150449844055423057960)) (node (node (lf 7315365901) (lf 1062940778772955174) (lf 7315365901) (lf 7315365901)) (lf 9224371956933029609626) (lf 3162439) (lf 1117010363385823284))) (node (node (node (lf 11745222795) (lf 891802890870751244) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 1062964968028782672) (lf 66524816023605) (lf 66524816023605)) (lf 16846250187) (lf 102265520603188)) (node (node (lf 846764701413228692) (lf 738671709728833556) (lf 846764701413228692) (lf 846764701413228692)) (lf 96716463925156082222497824) (lf 1135043461982863572) (lf 8855193845887406506012)) (node (node (lf 57727112241189) (lf 7231925407792333471780) (lf 57727112241189) (lf 57727112241189)) (lf 1728595) (lf 8657969249) (lf 9150593959243499175976)) (node (node (lf 62125695688745) (lf 8707773023381373927466) (lf 62125695688745) (lf 62125695688745)) (lf 139103053766869) (lf 3473761) (lf 9150512907644345892928)))) (node (node (node (node (lf 1204363) (lf 9150666041026793046100) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 1062957271447273520) (lf 33538661834789) (lf 33538661834789)) (lf 15101313184) (lf 3375485)) (node (node (lf 29139004497941) (lf 1098971775351734284) (lf 29139004497941) (lf 29139004497941)) (lf 94905178124558541550600218) (lf 16040943791) (lf 1116978477548142616)) (node (node (lf 2214830105) (lf 828743702276407316) (lf 2214830105) (lf 2214830105)) (lf 1026937276495052932) (lf 113643749955258445950943288) (lf 9298023790048298139676)) (node (node (lf 101166412513416) (lf 8707745998485074772004) (lf 101166412513416) (lf 101166412513416)) (lf 134705007206611) (lf 3359023) (lf 9150449847353957941294))) (node (node (node (lf 11074084997) (lf 6051198663690790535176) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 9002893911361545863218) (lf 1499191) (lf 1499191)) (lf 7852630117) (lf 756694358065217564)) (node (node (lf 5838921751) (lf 103359462211596) (lf 5838921751) (lf 5838921751)) (lf 4094124061) (lf 1990771) (lf 1080959575597105176)) (node (node (lf 1400995) (lf 6272640672762163413028) (lf 1400995) (lf 1400995)) (lf 1053955576127045770) (lf 2072701) (lf 7084369471799921393704)) (node (node (lf 7315218469) (lf 91264834207782) (lf 7315218469) (lf 7315218469)) (lf 8120885273) (lf 3350935) (lf 9150666020136072118318))) (node (node (node (lf 1122437) (lf 828737105206640648) (lf 1122437) (lf 1122437)) (node (lf 35737953558581) (lf 1062952873400860732) (lf 35737953558581) (lf 35737953558581)) (lf 1108016365720617126) (lf 95668450787374)) (node (node (lf 12550627475) (lf 1098999263142838284) (lf 12550627475) (lf 12550627475)) (lf 138551351550138) (lf 68727329169461) (lf 1135012667535654936)) (node (node (lf 88859811084653856798556166) (lf 9002776810074652622884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7315628045) (lf 115457138689183988937637950) (lf 9150512894450206359592)) (node (node (lf 91277957943849737030778894) (lf 846770192460939306) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 53332555816989) (lf 3162443) (lf 1117024657037197364))) (node (node (node (lf 10738581640) (lf 90166933094412) (lf 10738581640) (lf 10738581640)) (node (lf 35737953443865) (lf 1099008059235991632) (lf 35737953443865) (lf 35737953443865)) (lf 8389533805) (lf 136347495456820)) (node (node (lf 221207) (lf 6936723450620822208532) (lf 221207) (lf 221207)) (lf 869299194305118368) (lf 7986667575) (lf 7600842270470639566876)) (node (node (lf 57727112241161) (lf 9002812838871671652388) (lf 57727112241161) (lf 57727112241161)) (lf 118211795902611) (lf 3219847) (lf 9298275998224501112872)) (node (node (lf 7583834161) (lf 9003074050948594499626) (lf 7583834161) (lf 7583834161)) (lf 123709890928797) (lf 3162467) (lf 8265105220901695832128))))) (node (node (node (node (node (lf 155653) (lf 9150566950839874437184) (lf 155653) (lf 155653)) (node (lf 63225610018867) (lf 101160438923312) (lf 63225610018867) (lf 63225610018867)) (lf 778327) (lf 3309929)) (node (node (lf 1204243) (lf 91264834125836) (lf 1204243) (lf 1204243)) (lf 136902151184567) (lf 1135039063399416036) (lf 1135009371618508858)) (node (node (lf 1319063) (lf 8117333085738890510356) (lf 1319063) (lf 1319063)) (lf 565315) (lf 16577880247) (lf 9150368772665060474908)) (node (node (lf 57727112224777) (lf 828752498369429540) (lf 57727112224777) (lf 57727112224777)) (lf 1744981) (lf 3326229) (lf 1080959575597154350))) (node (node (node (lf 872488965) (lf 9298240000213807661152) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 1062960569982206000) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 3539325)) (node (node (lf 117108525670547) (lf 5369102348) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029082) (lf 1974385) (lf 864783491727163416)) (node (node (lf 6510092321) (lf 8117414150532183326740) (lf 6510092321) (lf 6510092321)) (lf 8486466157489704943750) (lf 16712106168) (lf 783718697629237288)) (node (node (lf 129204361715851) (lf 1062939679261327396) (lf 129204361715851) (lf 129204361715851)) (lf 121510330671253) (lf 3424565) (lf 9298086850338686091310))) (node (node (node (lf 1105927) (lf 6567779555349635563528) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 7453367412465659838520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906676901) (lf 864780749122306076)) (node (node (lf 1677893641) (lf 107759119400972) (lf 1677893641) (lf 1677893641)) (lf 4362575901) (lf 16846332147) (lf 131948911951896)) (node (node (lf 6778331173) (lf 7231871364596804927524) (lf 6778331173) (lf 6778331173)) (lf 7315480645) (lf 114852675792886373586534460) (lf 8855274917277769089064)) (node (node (lf 3288637453) (lf 828753597881057318) (lf 3288637453) (lf 3288637453)) (lf 104576584825608357357961242) (lf 3522881) (lf 1116992771199516724))) (node (node (node (lf 13624500363) (lf 1062930883167813644) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 8707773037675025088580) (lf 35737953558553) (lf 35737953558553)) (lf 13282196226605860028456) (lf 963865988708352046)) (node (node (lf 85835946946058649289785356) (lf 738671705970737172) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 516151) (lf 136905641320661) (lf 1080980466318344216)) (node (node (lf 8486285992611741450374) (lf 90165322580004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 999912930287337614) (lf 1958079) (lf 9150539916047970631720)) (node (node (lf 1071961176664260774) (lf 6936804527508742930474) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510321693) (lf 3195219) (lf 9150666024534118629430)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666030031676768320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 1098979471933243440) (lf 133603213631667) (lf 133603213631667)) (lf 1827031) (lf 3482023)) (node (node (lf 12013707411) (lf 828755793682972684) (lf 12013707411) (lf 12013707411)) (lf 136352328261814) (lf 138554371817700) (lf 1080987066810892384)) (node (node (lf 1269911) (lf 828743699055116308) (lf 1269911) (lf 1269911)) (lf 1614019) (lf 9150697582724241866934) (lf 1116978477548339228)) (node (node (lf 89462576903014139050622984) (lf 7453331372673524531236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7852499029) (lf 3473693) (lf 9150404811357684154414))) (node (node (node (lf 1409392645) (lf 1062952873400721468) (lf 1409392645) (lf 1409392645)) (node (lf 64325524299813) (lf 129749620490288) (lf 64325524299813) (lf 64325524299813)) (lf 1925283) (lf 95668450910254)) (node (node (lf 116558702747794) (lf 990889780730806284) (lf 116558702747794) (lf 116558702747794)) (lf 35738222026805) (lf 62129454063665) (lf 1008898681950502936)) (node (node (lf 1581217) (lf 9002902902068126203924) (lf 1581217) (lf 1581217)) (lf 13289160840) (lf 8389615675) (lf 8855220874082240544808)) (node (node (lf 1053944578863022218) (lf 1098968476817358884) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1108007568553951382) (lf 3506487) (lf 8265105211006091182126))) (node (node (node (lf 13355786375) (lf 8117306057544056471560) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 101162049732664) (lf 135801968320663) (lf 135801968320663)) (lf 7047274567) (lf 927833893154439208)) (node (node (lf 1946378251) (lf 115454224498700) (lf 1946378251) (lf 1946378251)) (lf 68723570810909) (lf 9224480056519836713138) (lf 1116992771199516696)) (node (node (lf 1026913085091496068) (lf 8707610890496253411364) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 7315529797) (lf 139104664527037) (lf 8043645199630836695080)) (node (node (lf 7315267597) (lf 8707709970787567370278) (lf 7315267597) (lf 7315267597)) (lf 138003542139083) (lf 3260741) (lf 1116998268757737524))) (node (node (node (lf 1171591) (lf 828752495148040204) (lf 1171591) (lf 1171591)) (node (lf 66524279136281) (lf 1062957271447568452) (lf 66524279136281) (lf 66524279136281)) (lf 15906726059) (lf 1116988376039227438)) (node (node (lf 85837127663781805736230924) (lf 7305649324896429572116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564855) (lf 136905641205973) (lf 6420223628153316507676)) (node (node (lf 26940786663461) (lf 1098968476816900132) (lf 26940786663461) (lf 26940786663461)) (lf 7583965263) (lf 8658067553) (lf 8265123222106065813544)) (node (node (lf 4362477615) (lf 9002857878166480322602) (lf 4362477615) (lf 4362477615)) (lf 8389369885) (lf 3318163) (lf 9150666026733141884986)))) (node (node (node (node (lf 1335429) (lf 9150593980134220103758) (lf 1335429) (lf 1335429)) (node (lf 1089973376418857106) (lf 107757508788272) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15101313244) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 990885382684229644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94902964506261946789871642) (lf 16175194343) (lf 1135043456478969976)) (node (node (lf 1564815) (lf 801722104512135188) (lf 1564815) (lf 1564815)) (lf 1613893) (lf 66528306077753) (lf 8265006121918684200988)) (node (node (lf 101716168319113) (lf 9002857874867945439268) (lf 101716168319113) (lf 101716168319113)) (lf 7852433429) (lf 3490079) (lf 7600923345159537033262))) (node (node (node (lf 4630683653) (lf 74770012012552) (lf 4630683653) (lf 4630683653)) (node (lf 93091568025198314593337380) (lf 6936804531906789441586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7315726437) (lf 117660831105048)) (node (node (lf 1237015) (lf 882808885621522444) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 16175186156) (lf 864786790262095896)) (node (node (lf 417827) (lf 1062930883168501780) (lf 417827) (lf 417827)) (lf 6107521035) (lf 16980599003) (lf 1008898681950601256)) (node (node (lf 7315267627) (lf 828753594659766310) (lf 7315267627) (lf 7315267627)) (lf 5839167513) (lf 3440955) (lf 8855446057362144362542))) (node (node (node (lf 13356032135) (lf 828737101985349640) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 882808888037507132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 1116985077504344104)) (node (node (lf 10537361547) (lf 134148203872268) (lf 10537361547) (lf 10537361547)) (lf 139100906021021) (lf 68727597867061) (lf 1008911876090232856)) (node (node (lf 30239321546759) (lf 765702101975515172) (lf 30239321546759) (lf 30239321546759)) (lf 7315628101) (lf 1139548161054572732) (lf 9298023796645367906344)) (node (node (lf 1433647) (lf 1098969576328790054) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 3211591) (lf 1117012562409111604))) (node (node (node (lf 11745222791) (lf 909817289648668684) (lf 11745222791) (lf 11745222791)) (node (lf 31339638497305) (lf 1062970465587003472) (lf 31339638497305) (lf 31339638497305)) (lf 15772246187) (lf 105564055535668)) (node (node (lf 990895282853224602) (lf 8707601874500905631764) (lf 990895282853224602) (lf 990895282853224602)) (lf 96718788228421268288241696) (lf 1135043461982748884) (lf 9150341751067296202780)) (node (node (lf 31339370061863) (lf 7305712384087305895972) (lf 31339370061863) (lf 31339370061863)) (lf 102158438002440724053245970) (lf 8657838145) (lf 9298167911833444024360)) (node (node (lf 62126769446959) (lf 990885382684540970) (lf 62126769446959) (lf 62126769446959)) (lf 121510733455517) (lf 3490145) (lf 8265096213702441074752)))) (node (node (node (node (lf 1335435) (lf 8855446079352376918102) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 108857020432432) (lf 33538661834773) (lf 33538661834773)) (lf 106994141370981130044981282) (lf 3391869)) (node (node (lf 46731190542357) (lf 101158828245004) (lf 46731190542357) (lf 46731190542357)) (lf 103916399648939) (lf 16040911055) (lf 783718697226534936)) (node (node (lf 4362346525) (lf 8707691946493453205524) (lf 4362346525) (lf 4362346525)) (lf 56630151012359) (lf 16712122612) (lf 9150539909450900865052)) (node (node (lf 101166412497032) (lf 9002893903664964468772) (lf 101166412497032) (lf 101166412497032)) (lf 121510330785941) (lf 3162419) (lf 9298023799943902789678))) (node (node (node (lf 13221568645) (lf 6567707497755597504520) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796967) (lf 9002902918560800620594) (lf 31339772796967) (lf 31339772796967)) (lf 7852564549) (lf 783715955829489692)) (node (node (lf 12282159251) (lf 103361072824332) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 7852679251) (lf 1116988373152940056)) (node (node (lf 1466531) (lf 747687701318516772) (lf 1466531) (lf 1466531)) (lf 1053962173196812426) (lf 68727329366077) (lf 8855256902879259574312)) (node (node (lf 4093992973) (lf 91266444820518) (lf 4093992973) (lf 4093992973)) (lf 8120967253) (lf 3375425) (lf 9298239972726016966702))) (node (node (node (lf 1384585) (lf 8707709954294892953608) (lf 1384585) (lf 1384585)) (node (lf 31339772813353) (lf 1098981670956695612) (lf 31339772813353) (lf 31339772813353)) (lf 66528037642281) (lf 819750800632234030)) (node (node (lf 12550627467) (lf 129749620686860) (lf 12550627467) (lf 12550627467)) (lf 138551150198940) (lf 112434676557187077582389332) (lf 963883575726948376)) (node (node (lf 100617059377319) (lf 801730896981262372) (lf 100617059377319) (lf 100617059377319)) (lf 12249124504285802479628) (lf 2056439) (lf 9298086847040151207976)) (node (node (lf 96218744414351) (lf 93463857463338) (lf 96218744414351) (lf 96218744414351)) (lf 6241869853) (lf 3391821) (lf 1135039055815114804))) (node (node (node (lf 1163400) (lf 1062939679260966924) (lf 1163400) (lf 1163400)) (node (lf 66524816023593) (lf 1099008059235991656) (lf 66524816023593) (lf 66524816023593)) (lf 8389533805) (lf 136352529055796)) (node (node (lf 221199) (lf 7231871355800711905300) (lf 221199) (lf 221199)) (lf 106115624304824) (lf 16712130803) (lf 7822203199355556839452)) (node (node (lf 31339370061861) (lf 6936804524210208047140) (lf 31339370061861) (lf 31339370061861)) (lf 133605361361107) (lf 3293443) (lf 864786790262145070)) (node (node (lf 62126769446953) (lf 846774590507466800) (lf 62126769446953) (lf 62126769446953)) (lf 139103322218653) (lf 3195235) (lf 8855401031261475225664))))) (node (node (node (node (node (lf 286725) (lf 8855446067257749012544) (lf 286725) (lf 286725)) (node (lf 92487031301390908245950482) (lf 990893079265738800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 778319) (lf 3342697)) (node (node (lf 3422724115) (lf 91266444738572) (lf 3422724115) (lf 3422724115)) (lf 136901614297257) (lf 1135039063399416036) (lf 1008913531800387648)) (node (node (lf 1319055) (lf 8707628896098669903892) (lf 1319055) (lf 1319055)) (lf 581699) (lf 16577781975) (lf 837755296490618908)) (node (node (lf 31339370061833) (lf 8707691955289546227748) (lf 31339370061833) (lf 31339370061833)) (lf 5704933445) (lf 3375389) (lf 1116988373152989230))) (node (node (node (lf 1409359877) (lf 122606552743972) (lf 1409359877) (lf 1409359877)) (node (lf 64325524332597) (lf 115454224498736) (lf 64325524332597) (lf 64325524332597)) (lf 1876131) (lf 3359103)) (node (node (lf 117108525670533) (lf 120952453464076) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150619963546) (lf 62129856946281) (lf 927833887449874456)) (node (node (lf 1319069) (lf 8707709960891962720276) (lf 1319069) (lf 1319069)) (lf 13356277897) (lf 8389615731) (lf 7084333443002902364200)) (node (node (lf 837765199679471754) (lf 1098968476817162276) (lf 837765199679471754) (lf 837765199679471754)) (lf 134705007206549) (lf 3359031) (lf 8265096203806836424750))) (node (node (node (lf 2617319431) (lf 6789140484234552836104) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957927) (lf 882806687403638840) (lf 101717107957927) (lf 101717107957927)) (lf 16443547845) (lf 1134996726765027356)) (node (node (lf 3825410057) (lf 1062957271447273484) (lf 3825410057) (lf 3825410057)) (lf 8389140541) (lf 16443662547) (lf 136347495333912)) (node (node (lf 125905424130181) (lf 747687703466000420) (lf 125905424130181) (lf 125905424130181)) (lf 5033730061) (lf 139105067245805) (lf 9150422822457658785832)) (node (node (lf 7315267621) (lf 8707691956389057855526) (lf 7315267621) (lf 7315267621)) (lf 104576584825608357357895706) (lf 3547567) (lf 1116994970222805044))) (node (node (node (lf 237581) (lf 747687700647411724) (lf 237581) (lf 237581)) (node (lf 66524816023607) (lf 990899676335702084) (lf 66524816023607) (lf 66524816023607)) (lf 16040960235) (lf 981880387217866798)) (node (node (lf 85837127537679366701088780) (lf 6567779561946705330196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 516143) (lf 139104664576213) (lf 1080981565829988376)) (node (node (lf 8486322021408760414342) (lf 990882084149395492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1071978770998050958) (lf 1126035162746568894) (lf 8265105207707556298792)) (node (node (lf 1071961176664260750) (lf 828755795293700138) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725987057693) (lf 3359067) (lf 8855301948771138011194)))) (node (node (node (node (lf 1106053) (lf 9298239982621621616704) (lf 1106053) (lf 1106053)) (node (lf 133602945163411) (lf 909830483788398640) (lf 133602945163411) (lf 133602945163411)) (lf 1827023) (lf 3178869)) (node (node (lf 14161191059) (lf 846770192460890124) (lf 14161191059) (lf 14161191059)) (lf 136351858475176) (lf 138554573168868) (lf 1080987068958376032)) (node (node (lf 1269903) (lf 6936777493816350752788) (lf 1269903) (lf 1269903)) (lf 1630403) (lf 2039929) (lf 1134992876326256668)) (node (node (lf 101716168335525) (lf 846766895268331556) (lf 101716168335525) (lf 101716168335525)) (lf 6241820693) (lf 3490077) (lf 8264979110216524578862))) (node (node (node (lf 2483134469) (lf 1062952873400983612) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299797) (lf 134148203872304) (lf 64325524299797) (lf 64325524299797)) (lf 1990819) (lf 107213658325016)) (node (node (lf 116558232961156) (lf 1062947375842476044) (lf 116558232961156) (lf 116558232961156)) (lf 4362575931) (lf 111225898279995991999184976) (lf 1080956277062172696)) (node (node (lf 1843361) (lf 81370840432660) (lf 1843361) (lf 1843361)) (lf 1605768) (lf 8255135803) (lf 9150368779262130241576)) (node (node (lf 3288686629) (lf 9003074047650059616292) (lf 3288686629) (lf 3288686629)) (lf 1108007568553853078) (lf 3522871) (lf 9150548926545760272430))) (node (node (node (lf 11208351879) (lf 738665112659066888) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 1062950674377605176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 1008898686447255592)) (node (node (lf 3959660571) (lf 120952453726220) (lf 3959660571) (lf 3959660571)) (lf 8389107741) (lf 2007157) (lf 927847081589604376)) (node (node (lf 125355399856260) (lf 765702099828031524) (lf 125355399856260) (lf 125355399856260)) (lf 5436383245) (lf 139104127525053) (lf 8265006128515753967656)) (node (node (lf 4093943821) (lf 882796793409601574) (lf 4093943821) (lf 4093943821)) (lf 9224371956933029675210) (lf 3293509) (lf 1117005965339246644))) (node (node (node (lf 1433743) (lf 846766893925957644) (lf 1433743) (lf 1433743)) (node (lf 35737953542185) (lf 990902974870585418) (lf 35737953542185) (lf 35737953542185)) (lf 16040943819) (lf 1116999921649516590)) (node (node (lf 103914386186389) (lf 7748371182666264117268) (lf 103914386186389) (lf 103914386186389)) (lf 1564847) (lf 139104664461525) (lf 7084306414808068325404)) (node (node (lf 31338833174565) (lf 6789203550022498926628) (lf 31338833174565) (lf 31338833174565)) (lf 62128917192783) (lf 8658067521) (lf 8855419032465845207080)) (node (node (lf 7583703087) (lf 8707746001783609655338) (lf 7583703087) (lf 7583703087)) (lf 123709890978005) (lf 3375457) (lf 8265069192104676802624)))) (node (node (node (node (lf 1138823) (lf 9150666037728258162766) (lf 1138823) (lf 1138823)) (node (lf 8929061901273685835922) (lf 990899676335603760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 123709958095008) (lf 3449251)) (node (node (lf 1220629) (lf 93465468026892) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665770) (lf 16175194319) (lf 756690501989793816)) (node (node (lf 1826959) (lf 9002812830075578630164) (lf 1826959) (lf 1826959)) (lf 11953940565910645915652) (lf 8121131065) (lf 8855301932278463594524)) (node (node (lf 101166412513444) (lf 882795692287361060) (lf 101166412513444) (lf 101166412513444)) (lf 64327135043605) (lf 3162407) (lf 8265006131814288850990))) (node (node (node (lf 4630814725) (lf 846751500762972168) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 8707709977384637136946) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7852597349) (lf 131954482479128)) (node (node (lf 3691192343) (lf 891816085010481164) (lf 3691192343) (lf 3691192343)) (lf 33539064504349) (lf 1974510) (lf 927837185984806936)) (node (node (lf 1351843) (lf 1098959680724336660) (lf 1351843) (lf 1351843)) (lf 99740291233317385788735498) (lf 16980598971) (lf 1080956277062271016)) (node (node (lf 4093992997) (lf 846767993437683750) (lf 4093992997) (lf 4093992997)) (lf 8120967255) (lf 3506491) (lf 9150593962542034059310))) (node (node (node (lf 1188972292462395396) (lf 1062924286098276360) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9076653868811560468630) (lf 8707746011679214305340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781927) (lf 1116999921246863400)) (node (node (lf 12550643867) (lf 1062964968028782604) (lf 12550643867) (lf 12550643867)) (lf 139101174472861) (lf 66528305913909) (lf 1080969471201902616)) (node (node (lf 56628540153895) (lf 765702103586127908) (lf 56628540153895) (lf 56628540153895)) (lf 6241689613) (lf 1056891) (lf 8265069178910537269288)) (node (node (lf 26941189349415) (lf 1062940778773151782) (lf 26941189349415) (lf 26941189349415)) (lf 6510321755) (lf 3260743) (lf 1080987063388209204))) (node (node (node (lf 13892968591) (lf 90165322481676) (lf 13892968591) (lf 13892968591)) (node (lf 66524279119913) (lf 1098999263142838352) (lf 66524279119913) (lf 66524279119913)) (lf 1941613) (lf 136347495333923)) (node (node (lf 270363) (lf 9002749779680795328532) (lf 270363) (lf 270363)) (lf 96718788228421268288176160) (lf 8121147479) (lf 783712100559470620)) (node (node (lf 57727649128487) (lf 8117369123332002562084) (lf 57727649128487) (lf 57727649128487)) (lf 120410953392339) (lf 3162371) (lf 9150666016837537234984)) (node (node (lf 4362477609) (lf 1062942977796210730) (lf 4362477609) (lf 4362477609)) (lf 139103053766813) (lf 3514795) (lf 8855392024062220468288)))) (node (node (node (node (lf 1335443) (lf 9150666042126304673878) (lf 1335443) (lf 1335443)) (node (lf 64325524299827) (lf 111056043720752) (lf 64325524299827) (lf 64325524299827)) (lf 1892581) (lf 3416479)) (node (node (lf 46732801155093) (lf 103358119936012) (lf 46732801155093) (lf 46732801155093)) (lf 103916399583387) (lf 16040911023) (lf 92362466721816)) (node (node (lf 6509830173) (lf 9002839851673342902292) (lf 6509830173) (lf 6509830173)) (lf 12027736550504384708614) (lf 136905708437688) (lf 8855446047466539712540)) (node (node (lf 1400875) (lf 9002902910864219226148) (lf 1400875) (lf 1400875)) (lf 134704470319301) (lf 3309875) (lf 8265069182209072152622))) (node (node (node (lf 11074183301) (lf 9002677715489687502856) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 1098976173398753330) (lf 30239992635415) (lf 30239992635415)) (lf 6778560549) (lf 89620667072540)) (node (node (lf 14429642899) (lf 1062952873400696844) (lf 14429642899) (lf 14429642899)) (lf 4362575925) (lf 7852679219) (lf 1135002771930857496)) (node (node (lf 1351717) (lf 6567788577942053109796) (lf 1351717) (lf 1351717)) (lf 5436432453) (lf 114852675792889672658419772) (lf 9150404808059149271080)) (node (node (lf 7315365931) (lf 1098969576328527910) (lf 7315365931) (lf 7315365931)) (lf 6510256153) (lf 3408193) (lf 9298276001523035996206))) (node (node (node (lf 11476787339) (lf 74773770665992) (lf 11476787339) (lf 11476787339)) (node (lf 31339772813337) (lf 1062952873401057340) (lf 31339772813337) (lf 31339772813337)) (lf 13282196226605860044900) (lf 837765199141748782)) (node (node (lf 14698111115) (lf 1099008059235991564) (lf 14698111115) (lf 14698111115)) (lf 138551351550108) (lf 112434528969722038816768052) (lf 1008919572671741976)) (node (node (lf 100616656707719) (lf 828752495148138532) (lf 100616656707719) (lf 100616656707719)) (lf 12249124504285802430476) (lf 2056431) (lf 7896161319033439420456)) (node (node (lf 131403384971431) (lf 93465468076074) (lf 131403384971431) (lf 131403384971431)) (lf 68725718605853) (lf 3457357) (lf 1135043453861691444))) (node (node (node (lf 1310862) (lf 765703198936973324) (lf 1310862) (lf 1310862)) (lf 66524816023577) (lf 925805) (lf 138549404860468)) (node (node (lf 778263) (lf 6567806583544469602324) (lf 778263) (lf 778263)) (lf 869299194305118368) (lf 16712130791) (lf 8043564128240474112028)) (node (node (lf 26940786647049) (lf 7231952429390097743908) (lf 26940786647049) (lf 26940786647049)) (lf 133605361377491) (lf 3178761) (lf 927837185984856110)) (node (node (lf 1466419) (lf 846777889042399280) (lf 1466419) (lf 1466419)) (lf 139103053717661) (lf 3309923) (lf 9150548936441364922432))))) (node (node (node (node (node (lf 155655) (lf 9150593972437638709312) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 101162049536048) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1843423) (lf 3285391)) (node (node (lf 10134659219) (lf 1062940778772611084) (lf 10134659219) (lf 10134659219)) (lf 136902151184553) (lf 131957302051044) (lf 1135012670153392192)) (node (node (lf 1564833) (lf 9002776801278559600660) (lf 1564833) (lf 1564833)) (lf 614467) (lf 16577781943) (lf 864776894657495068)) (node (node (lf 57728186064937) (lf 7231970443788607258660) (lf 57728186064937) (lf 57728186064937)) (lf 7852433491) (lf 3391773) (lf 8264961095818015064110))) (node (node (node (lf 2483101701) (lf 1004406082002976804) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864341) (lf 120952453726256) (lf 64325255864341) (lf 64325255864341)) (lf 1925351) (lf 3383707)) (node (node (lf 85771907383428) (lf 6979715084) (lf 85771907383428) (lf 85771907383428)) (lf 9224227823600260169882) (lf 62129722695729) (lf 954855485616750616)) (node (node (lf 12953329821) (lf 9002857866071852417044) (lf 12953329821) (lf 12953329821)) (lf 1622212) (lf 8389615723) (lf 7600842277067709333544)) (node (node (lf 1053944579064422562) (lf 9003001990056021557284) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1761367) (lf 3408183) (lf 8855392014166615818286))) (node (node (node (lf 4764803079) (lf 7231862342004387381256) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 882806689014251576) (lf 101717107859607) (lf 101717107859607)) (lf 16443547813) (lf 783718705078321192)) (node (node (lf 1269787) (lf 111056043720716) (lf 1269787) (lf 1269787)) (lf 4094074909) (lf 16443662515) (lf 864791188308672536)) (node (node (lf 92370051022980) (lf 8117315080136474017828) (lf 92370051022980) (lf 92370051022980)) (lf 7315480589) (lf 139105067180221) (lf 7600923341861002149928)) (node (node (lf 4094042125) (lf 9002839861568947552294) (lf 4094042125) (lf 4094042125)) (lf 104576584825607806998102042) (lf 3178821) (lf 1008911876090232884))) (node (node (node (lf 5301985295) (lf 765702099425329164) (lf 5301985295) (lf 5301985295)) (node (lf 31339772715033) (lf 107759119499332) (lf 31339772715033) (lf 31339772715033)) (lf 16846266603) (lf 1008901984982138926)) (node (node (lf 85837127663781805736280076) (lf 6936714443421567451156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1581247) (lf 139104933028069) (lf 1080987063388209176)) (node (node (lf 8486322024707295297670) (lf 90166933192740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1071978770998018190) (lf 8658067577) (lf 8855401018067335692328)) (node (node (lf 1071961176664227982) (lf 8707691958588081111082) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389369941) (lf 3391835) (lf 9298023806540972556346)))) (node (node (node (node (lf 1138821) (lf 9298276011418640646208) (lf 1138821) (lf 1138821)) (node (lf 1089973376620322978) (lf 103359462211632) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1843297) (lf 3277173)) (node (node (lf 12013756563) (lf 882798990016725004) (lf 12013756563) (lf 12013756563)) (lf 1116998273120780456) (lf 1957999) (lf 1135030262339436640)) (node (node (lf 1826971) (lf 7231925398996240449556) (lf 1826971) (lf 1826971)) (lf 1663171) (lf 70926621122665) (lf 7084387479601361141788)) (node (node (lf 92919941079177) (lf 846766896878944292) (lf 92919941079177) (lf 92919941079177)) (lf 7852433477) (lf 3522845) (lf 8855274920576303972398))) (node (node (node (lf 4630618117) (lf 666607512983797768) (lf 4630618117) (lf 4630618117)) (node (lf 64324987297813) (lf 129749620686896) (lf 64324987297813) (lf 64324987297813)) (lf 8929278100447367282850) (lf 95668450738200)) (node (node (lf 954848892909928580) (lf 846777889042399244) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738222026781) (lf 111225898279995991998988336) (lf 1116985074618007576)) (node (node (lf 15101075617) (lf 1062930883168305172) (lf 15101075617) (lf 15101075617)) (lf 6107553867) (lf 16980599027) (lf 9297942731852075089960)) (node (node (lf 4094042155) (lf 765703199339659302) (lf 4094042155) (lf 4094042155)) (lf 9076798001593970114710) (lf 3359035) (lf 8265123225404600696878))) (node (node (node (lf 13355835527) (lf 9002749773083725561864) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 1062950674377801784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 1008913530189774888)) (node (node (lf 6107144219) (lf 6979977228) (lf 6107144219) (lf 6107144219)) (lf 106115557187741) (lf 68727329415253) (lf 954868679756480536)) (node (node (lf 1368103) (lf 6789167521225479897124) (lf 1368103) (lf 1368103)) (lf 6241787917) (lf 1139548161054703836) (lf 8855301938875533361192)) (node (node (lf 7315169293) (lf 91266445082662) (lf 7315169293) (lf 7315169293)) (lf 9224371956933029675162) (lf 3342661) (lf 1117009263874179124))) (node (node (node (lf 1695887) (lf 882795691481792524) (lf 1695887) (lf 1695887)) (node (lf 35737953542169) (lf 1062960569982255178) (lf 35737953542169) (lf 35737953542169)) (lf 16040943787) (lf 1135002774548742190)) (node (node (lf 121508719730837) (lf 8117306064141126238228) (lf 121508719730837) (lf 121508719730837)) (lf 35738222010417) (lf 1135043461982863588) (lf 8264898035527627112476)) (node (node (lf 22542605918217) (lf 6936777502612443775012) (lf 22542605918217) (lf 22542605918217)) (lf 7584096337) (lf 8658034753) (lf 8855446054063609479208)) (node (node (lf 35737416622121) (lf 9002893906963499352106) (lf 35737416622121) (lf 35737416622121)) (lf 139103322218715) (lf 3408225) (lf 8855365002464456196160)))) (node (node (node (node (lf 1204359) (lf 8855446078252865290324) (lf 1204359) (lf 1204359)) (node (lf 64325255864371) (lf 107759119401008) (lf 64325255864371) (lf 64325255864371)) (lf 123709958095008) (lf 3187075)) (node (node (lf 15944596496403) (lf 1062942977795899404) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124558541550665754) (lf 16175194287) (lf 864776894657298456)) (node (node (lf 8191210140627507527822) (lf 7231952420594004721684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 15369674949) (lf 8121032761) (lf 9150449837458353291292)) (node (node (lf 92919873962120) (lf 882795693897973796) (lf 92919873962120) (lf 92919873962120)) (lf 121510330785989) (lf 3424553) (lf 8855301942174068244526))) (node (node (node (lf 10000343173) (lf 1062924286097981448) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593222676) (lf 9002857882564526833714) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7047258181) (lf 138549404860440)) (node (node (lf 3691175955) (lf 909830483788398604) (lf 3691175955) (lf 3691175955)) (lf 68723570860085) (lf 1974508) (lf 1008901980485435416)) (node (node (lf 1368227) (lf 9003074038853966594068) (lf 1368227) (lf 1368227)) (lf 1053962173398212802) (lf 16846119099) (lf 1116985074618105896)) (node (node (lf 2885984269) (lf 882796790993518630) (lf 2885984269) (lf 2885984269)) (lf 6510272537) (lf 3522875) (lf 9298167915131978907694))) (node (node (node (lf 1122439) (lf 9002812823478508863496) (lf 1122439) (lf 1122439)) (node (lf 1515577) (lf 103361072988220) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 1134999476013858856)) (node (node (lf 14698127515) (lf 1062970465587003404) (lf 14698127515) (lf 14698127515)) (lf 105565801365660) (lf 68727329300565) (lf 1116998268757737496)) (node (node (lf 88859811120685952419553314) (lf 8707628904894762926116) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 7315431437) (lf 1007727) (lf 8855364989270316662824)) (node (node (lf 25841409253391) (lf 828755793683021866) (lf 25841409253391) (lf 25841409253391)) (lf 68725987057755) (lf 3342663) (lf 1117015860944044084))) (node (node (node (lf 10738581640) (lf 990882084149297164) (lf 10738581640) (lf 10738581640)) (node (lf 66524279119897) (lf 129749620686928) (lf 66524279119897) (lf 66524279119897)) (lf 68727060930667) (lf 136350381572148)) (node (node (lf 270359) (lf 747678905225494548) (lf 270359) (lf 270359)) (lf 106115557171361) (lf 8121147447) (lf 7084333436405832597532)) (node (node (lf 57728185999399) (lf 801730900605157412) (lf 57728185999399) (lf 57728185999399)) (lf 133605092925651) (lf 3187075) (lf 9298239969427482083368)) (node (node (lf 7583703081) (lf 1098971775352045610) (lf 7583703081) (lf 7583703081)) (lf 139103322218709) (lf 3539297) (lf 9150539929242110165056)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855446081551400173658) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 990902974870536240) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 3441021)) (node (node (lf 83418980732527781374738436) (lf 107756703318028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7010609527555859234970) (lf 16040714415) (lf 819747494782369816)) (node (node (lf 4362346521) (lf 7231970434992514236436) (lf 4362346521) (lf 4362346521)) (lf 14430101703) (lf 136905708437688) (lf 9150666010240467468316)) (node (node (lf 3959808043) (lf 8707773020082839044132) (lf 3959808043) (lf 3959808043)) (lf 134704470319253) (lf 3375413) (lf 8855364992568851546158))) (node (node (node (lf 13221666949) (lf 6125057697579801018376) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855654) (lf 846777890384609336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16443613413) (lf 819744752848519196)) (node (node (lf 12282159239) (lf 909834881834975244) (lf 12282159239) (lf 12282159239)) (lf 35738221977629) (lf 7718199347) (lf 100059182432280)) (node (node (lf 3557105701) (lf 6789149506826970382372) (lf 3557105701) (lf 3557105701)) (lf 7315529803) (lf 114852675792889672658288700) (lf 7084387486198430908456)) (node (node (lf 7315218445) (lf 6936804525309719674918) (lf 7315218445) (lf 7315218445)) (lf 8120868889) (lf 3440961) (lf 864791188308672564))) (node (node (node (lf 13624270987) (lf 1062924286098538504) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 9003074060844199149628) (lf 66524279136309) (lf 66524279136309)) (lf 13282160193960349040680) (lf 864786796906020910)) (node (node (lf 14698373275) (lf 6125057704176870785044) (lf 14698373275) (lf 14698373275)) (lf 532543) (lf 112434676543674628493180980) (lf 1080977167783411736)) (node (node (lf 100617059360903) (lf 846766893926055972) (lf 100617059360903) (lf 100617059360903)) (lf 44535523139655) (lf 2023663) (lf 8265096200508301541416)) (node (node (lf 131403384971407) (lf 1062942977795948586) (lf 131403384971407) (lf 131403384971407)) (lf 6510321749) (lf 3359055) (lf 9150449851752004452406))) (node (node (node (lf 10738581640) (lf 91262686642188) (lf 10738581640) (lf 10738581640)) (lf 66524279021593) (lf 1024109) (lf 1135007172595253302)) (node (node (lf 86441664369572614215221262) (lf 7453250299084138692628) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 106115624304800) (lf 16712130775) (lf 8264925057125391384604)) (node (node (lf 57727649128485) (lf 828752496758816804) (lf 57727649128485) (lf 57727649128485)) (lf 133605092909203) (lf 3293449) (lf 954858784151732270)) (node (node (lf 32439284441139) (lf 882806686598234160) (lf 32439284441139) (lf 32439284441139)) (lf 794719) (lf 3178857) (lf 8265123235300205346880))))))
set_option maxRecDepth 524288 in
private def p14684 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x792046c70b05ee0a3436282e705b61f74046839d00b2015c29dc4190fae19ec33b82fd076e1f441bc80c1003e036c363430186a21502046c097048a023206ec399109d025e46f80c3107d02361c1839d0472023441c8843012e0bf4423839707d6212a046c39d011a10543eb83e5018623ba046c39d01860bf41cc839711ea271c474402785ce009c0958300804f0bdc14686c505ce19ec33b8737004e00dc1ce808d014e02b416783f90fae052c01b80ad014e2a1c28480c106ee03741d2c21304a90236362839d011a0bf21cec40b080e2ad43e84027831624ec06282cf0f8a2a2c03b878500d2009c0cf894c818b1c2c062801085fb2a1c3e883b703cb10643eb40c5904a21040628965082a2ada0c5c1e915161e120b1c16102ca11440f240c5874a0e8c4b589c712c1020e01087370f9607d4148895c804319dc0108083028e05240068039083a1cdc5458785150607a44d940838006008404186c505521f743e582df0ada047c17985bf0c2a165c33b8aa70e6e05240fa84470316030c06289c71239008614880830cee2a9c39b82fd0706051c0a480210072111c545878502c607a44de8ab9136d0bf61488677154e1cdc27887cf028e052401c8a8b0f0a058c0f487391379058e20e88fb02c5052e1db87d0810719dc55940038106052c17382fb0006020c17e814b0d8a13c43ee828d156208e41c1894111ce09144b78085040a16742f585cd073a261c0198302873b0e841ce853a85fb13c43ee83a5073e052c173859b05fa2a8c4c081270fae0f94385459b8d8a0a34558853b904e2a1c3e883b70fae04bc20a414b92f61f72041c0030cee111c0a440038fba052c29d800312f60b9c17d897b0d8a0a3411c82451562264c473896f010a08142cd86170c1a137404d8082800725ec173800302560bf2001c97b1562000a041caa50e15000e1468245047225ec4c9896f154a00441c184dd0c1a184430b85eb0b36173410280030606020c4c3803f014d25ee3e58291058a25ea2d4c6150b512ade1f287d68a77052c29d87dc956700f40a349c7871e2aea29dc7370a761f2c14881f5058a27f229dc677028e05240068039083a2a2c0b1414b8cee1f745598ab7138e26fc29d89c50886052c01c807a957700a455cc4dd06062aa43084ab795320a42559cab3127d2ad61db87d695671f744a0829115632a94166870a954b049c17f4315809a0c54541426788820c6206ec04904cd034e069801e8157037405548fb8092014c19547df80a6115c191431580e601c400f430386060c5239ec3f708291ce61c9838f11f51b2e176806d01611b1e03481168b1f17142c7469f8a6a0a82134c493092210ba132c2690d8e1a8c132869e8d8f09f4135873884d309fc134827b0d8d173e2248aa4812f0c0c0198097062a081404085c681430c0c01980a10b9e0c52133c01f024a034e03480d3022d098613382608a0b102c282832107590a8e17482a284cf099c13c82630e79099e3a882670fbd098636586af04c21b5a557c82f155b01240b2482f88aa11442b24205826608122bfc6030bd615fa152c2e9054903ce06a80f283cf11cc03181aa83a30bb40f341bd837a074444681b3117907460e881af112d06f6444889d037a22a23e1c43708c11efe24e8499085d1afe41786bf155a1efc13e87c2955b098c13587ca8d7f20bc36286bf04ca1b02555c55b0a412aa62f585cc954f1124020814a8b9f173c2c1c5b90b052a9602085dc93bf115c4ef4aa385ce04bc17e4aa1825e0bfa54fc06d00f92a7616a82fe953715b41794a9982560bfa297c52f0ac92a4e186840d08160c8a48bc12d1525031606280c3122d020630b859a80f70204082807a952f04d401e814a952b101c097841880f301bc03c424185c60902027c30d009e01d419148f7848a277a2ccc6270b3105be06188e302de23da072c3ff082203942c3c5ef0a6318742c3452f8a6214bc2174a9380da01fa541c13702c5277e09b89de94c30b9c141830091832a0c53488c114c12a0e541834506862342541ca6f06ae231a539c2e7060123061a3834311812996206807515050d9618681e706ca014c191435386a629a41aa88d086a70d4c1ac88c0910727441ab8882919b2334539835714c92a462e085f38bea17ca547c52d01a20a5a1fcc40707f21052546c12f06012a2e036812b00ed12ce24b84b2951314240608250950f142406083aa950b041408181e70abe094a058c49703cd02ae29983ce802302c400880aa8c03101c20c4005861e0012044c087014d001623980630671000e00280030c01021e0448087022d2a0e24f836495030bb40f24601897a08122ecc40d06c9174630b85d88aef15dc2e845dd826a052a000c005000211340ac458b8b16182c2ee45798af218022e9c5790ba51656224814c83c30bb40f0448d8c2e16520a6c13502991226246841f09110bfe17382fe94ff14cc06b83ce93bf014c0b24831859e049c17f44f38b5e189c30c42f585be0bd2278c4f3084213c2417c82f106209dc12f86c6906320bc3ef825d0dad20be138825904de1b2a0d2c02d1112073c4ef402d838a070c0d68896805721a44b481bf1299009e09b81db0349009625584a9149d008e012802b0046009c430402b804a20e4016882e804b00940158031106107460e881c9037a222253ec12305e5) (q (ReplayFast.packedGroup 6 0x17bc3e58531029504a61b78571055211e41f08129063a102e09086c4825317bc2f885cd0bb615042ab84af02fe12b2001c00302520b5439b87cb03ea01ec02c86c50522051c20543fb80da2a02046c3fb01190e6e01c85dc810701b404142f58ae60bd4180ca910639052e16887c500ca03340734129818a1f5c38583e3029604a44b28a270b9e28541a688a482531c2c001873703ee04a43ec84810292019443b42fd8696227a0c5c5870639052e001870b0e6e1534094807b00b2051c0328868825307dc3ec84b303d21e12062c12d0c01023609483148107125c540400f893e2a02001c6c5001e1f2c00183010119003e00184070119000e148808d0fba0b3c3e28003031605240a3841d083e003400780390356031454587851506067c4d74003811a000c0a58082811b0b74046853a8187150404ac5cd0bdd0236362839b05fa0a4417b82e7051a1c2c0018083012a053c3ee808d01850bf614882fd03171cdc0a3803903150bf6148800305fa020a205c27912b90e4e1738a8c80071b1420583930f96000c180c4110fae1f741f082a90ada047c39b827905e616f42e685c10be60c741de87cf07360aa44c083f310d61f4c2948300882304a4300440b87260b72203c12714e5002e00584ce8727000c29d438b892a0d9a0b7c43b1571000e00182908147125425a40038fba000c05180c5073a052e39b814f02960b3c1c586c502de0a321c5c4f10f9e25ac1c5839312ca03bc471416f87f21f5c1db87d101821424069837704aa024410940c58e6e053c0a582cf018a05240a3841f0886003c0d58406818b1cdc0a7814b05ee1b14420816f01de18044b283e10fad028e00180c508620524385814f05ee0b9c39b86c5051a102c17e808d0145102e3ee814b0186028a203c40702f220cc42a81bf10a1101e4538a2f037e2772062c0c507370e6c1cec039028d023630087d7011a0edc20587d08737173c19640c5851a1b143858003029e0bdc17387dd0e6e0e74062839b011a00443e7809b11c50e6e00182fd829e1cdc0a5c1e903ee1e1436587d8818b1b140a7818b108203140b7409781221324109400384ae000c2188149012d028e3ee84f10f9e135c4b5409781461c2c3ee86c5012e13c400887cf09ae026c47a40978d8a0e74146870b05ee0b9c3ee87370736025c046c60105fa02343eb83770295025e39b87dd0e161b14146809707370bdc0c580c3873a210406188e30c020bf43eb839b07ca25921b2c2ed06c9058e09b816287ff04dc55740e5823a03921a9c35311990996203873c84c3099413042df85be2a6a19ac10715090c1e1838334863b0ffc2084295860a0c72121c2e30485055e098815682b304c40ac423f85c608fa103c2e10529076617281d8826704cc103437385be29f2179c2df05e50bc616f82f086130c241b943c588020f122e1c5c50b8516de2e285b68b5b17142d640ff8bea03fa2c6c5f50b1916e62fa85e88b0316e42c0400b8bd6002a2edc60b0c11168e30a85a28b9b187430d45b18c3a179a2d7c61d0bb5169630e85b08b4318742d045758c4e15d225fc627097d167631385e48b37189c2ef45978c4e16ba2c9c6270b491646303860e8a0b185c28243a38c2e0e8a2bdc6170bc1156631485588aeb18942ac441b8bf6106a282c5f90835133e2fe841a81ff164c07f44bf8b2203fa005c57b00150e8e2ba800a807f00fc1d1831885270b84149429785c20a5a14cc2e105310f1e20083c6878710041e14361880a0d82133c30b04cd02ae20480aa85d30ba434f44b9826e2ab220cc45711ed105e0958a9e87f304a41fc441585c22a3a058c2ed0161104e1fa8a7e83c70bb40f14147826a051a0a4c135029106a609c81a8834f04e40d343cd88120f3218cc30b06310cde187833686c710341b14367881a0d9a127c2eb049d094e175825284ab0bac12a42a785d20a9a150c2e905410a7e174829e82cb04dc0b24167826e059a0d5c1390355084609d821082c304dc0b043af88160eba1d6c40b07590eae20583aa849b0bac126425185d609421e8c2e91061085609d8214841f04ec10742138276084a191c30d06450ce6187833886770c3c19d438186220e0217dc2e705f50be617382f8879f10241e743a588120f421cfc40708250c56203841683cf0c343ef41e58272079a076c447152d03760938a9c81a7102c54340a585d62a22041c08301470bdc36281e50d8a0e7414682f705ce19ec33b873707f2034c3eb818b0b2e24ec05180a501da091c1db81170fa2141418a40838d8a020c04ac70b0fba13c43e780110136133c47a4083873a0a3438582f705ce12e4041809501ba023633b841900ae0bf404687d7076e1f4428480c106f20e9206ec28d012f0bdc1ce804905ce023416d4095812a0bdc3ee8097048a0e7420c87d707ca0e7406182fd1086212c25e80dc81070e74146870b0fba020c46f824511ca12f425f88f511da0e6420a8ab711dd020e146870b073a10643eb83e505fa0e7c1cd8947134e091425e89748007020c001853b825629ca046c0590a75009e24b84b4804301fc0268a828007020c00182f7051a1f7401080270d8a0b9c39b808d0b2e034c0f2c7cf073a0792069c39d00b2015c1fc87d70cf619dc1db82fd0fa20de406080d28b2f062c47180c310810236362839d05ee02343e781e5877a) (ReplayFast.packedGroup 6 0x17140c68193089205a404285e7095607b4534885f00662742042c44914aa29641a688bc807b12ac4d14017802e1712019c029008a05642be8054802f1124042801703920d2c1a888b2802f0214255855d088e15442f384ab007a111c224843114aa297c4928033072a005c18189cb0b9211340ba85e8810b02140e48085094e157422385510396023c0ba89c9042a06f2047c47f0eed02162ae84470aa2296404281f70bcd02162f381f90a6a2a94040c75305921cc200bc44914aa00f449280330862111c52f83950606172c2c885c7010220b4415848f029e023c00b8a35097a088c042816f0266081426f850f09ee0284295836082a71ddc162874e811f108420f855d042a054c1528245011e08422f3c5e705920b141668709154a1f222f3c7db058e0af43908aa5101917162e281c9038e21ea2e2c86d0396264210ac41f083a085229ac1f915321d4c16686ec807b00f40a34077824a01da292c3650392071c46843659172072c52c421583ba2a0c00a81a882a7157415082a303ba01840d44017884210741228153002e0852027c04f06c90f5e2ae84b482bf04ec0af415782ea055a061c3d70185073e0e78534882715a429243ff8b8a0ffa183c2e50bcd05760688306817f02fc0ae43df823a0f7a1b9c57306e50e2e037838a8813102420946158202043403e4611838206b44f4460f85ba0354153460d830605ec0c3884c815f00f40544087810e02ba21dc50908750dd61f98374879f13dc120437586ea035e06b83ce8c17157c2ae84cb04d105760ae82528c131824110821f12551826488822f1475181e3038a3d045e244a303c221043e24d2206c40d00de045a300c6310c6610ba11ac699013a1c6a0cbc1ff0469059e25a81970926059a2ebc55d0a9d16561b58754808301042ca40a180660c0c2e38081010a081412180a08afb12342be45818852108424544778b02175a1d7c60d075d055e22681d50476055a22ec4b50911045623b845c82130454084807c82b31134022817902b117f623581aa8bf7022c10945f9878220422f6c41d0bd900fe220803e8bef0dbc36f40ed832603b22fac4430735104627b84108b4b169414b45f38be6088411188388be720ec11788428be311ac243447988d20ce21d7c4db08f211720aac1a9084e2a0a0a9c24502c904c628483ae801704c40a98155001517b6213848a81df109c24140a981de02a22f5c513000517a62bc845e8bcf101403380fe8bcb0bac176845700a6059a2f0c46909050ac6383870505621c322efc44b008e0a522edc44b0f85174601c84470bb9171617582ed0b8701240b0457585c214ac2ba45b18b2616ea276c4e509da1efa2d7c06900d6007a097c12f0629166e1ea832f06d229b22c7c12b050e29ca2b6c5a90b6515ae2b5818702f626a22b5c969030228ba0c1c56b0306260c0be8a06830706240c1895c8ad7214c42c817f108903ce08e80f2848709ac05a84f70485073e2b581cf0396259a2b5c8a7038a21e22abc557113607144354557839e072c4ae45419162070c4c24535935228bc0e188da8a5311f423f88228a4f149c527851514f5149e288851714a1149623d8542875f03041d740c38a52030a282c57108f614a41eb854080eb127c03a836689f3257c44e81b713b1137623581a889af06a402e807c81e7033429683d9053203cc07344cf86ea0eaa0f2c49f03c912ce2948540880707fc20a40b98172100a21dc0c10759100e20182e109f207fc208c24106c316b42ac40c38ad6030a0f2c07503a1003e53281e5001d0bd600b80a681e716342da400f80ea003a056c12500f9000e1b08003015a1f62001c00306de0d82056c4110007000c21d8125015a12cc3e581f50e6e07ac0fc87850fb201b4058807f02b606440c786bf147e07044bf40f182460bd2056c43b0006283c25987cb058a0ab43ee87c50a6a0354151812500f603cc07883fd006e022c05644b380062a6221dc00308762a643e581eb03f21e1401387d8895f016c48b443b8e16000c54c8a0f05861f2a104c5b10bdd057e0af8209003d102e0cf89d8829b00f40a643df87ca15ac18e40038192000a1e2c46b034d0e8e0e1889086c303143eb435d8a9a0e7a18dc3ef06290c1e296832f0789050e037807c8283016c03c412980b62a2a07dc875112206b445140cb8b1e188a064c05b00f5020e0e78890800710ec06480c50fae1cdc15480030e160b543e5812303ea0f7a001c43b000603143eb8737055204741f180830f9615cc17a831d02f617dc2e18372810703143eb83e3023a10ec09480c905520b443e28065019a039c2c285310b2e17bc18e8555053206740cf80830f09032621d80c50fae03243e581230fba1cdc15483e103ea0bd2064c7dd0876032416780c50fae0aa43e2852b08160e92064c6750cf20aa406287d70fba10ec38580030e6e050c0a0856b023a0f9418e85ef0b9a16bc29885ed0b36019423f83a506ba039c075835b0a86155c29385290a4a03ec06480cb072a137430685d10a0a0e8c183831b06c112b60248a82887704a406287d708230da405187cc874b15ac1f0847f0187030c18e414b81ae0e92094c7d900061cdc15480c50fae15c41b781290fba07dc0a5870b05aa1f2c09183df85ea0f541ef87d30f9e102420983750fa20edc362414b855204741f1831d05ea))) (q (ReplayFast.packedGroup 6 0x181a30dc79503ea1ca22bac06b002e15d42fdc4b7088217ca2bac017092e0f042f544f5858a09f416f406b802e157c03583a5896e084621f851a82cf0da40be406b8a7604ac00b849702ce08440f483a500d61cca1d2c01702ce08440f4853b0256125c0358a990552125c20f87710ace134c25b843f0882032c37783d1034e1d040cf89f713de0d3444c4211892e1e0424b84950f3a10143da85670a76095c54c82a902561074247855f09a611fc06584490dfe0a041e880210e521e3409f852b0a7a187c30c85a30aea08cc27a81fd0a4a1eaa0b3c0170c3607a41088a99055204ac29d8495092e01ac1e081210eb20da41d2852b0e8a0f442fd86f280d70a0425b844300b601fc03581668c37005c24b849515320aa430b877d06d212dc22085f3092e05f4391461782420f043d08369074a14ac3c883d10bf61c0a209c065082514e619789f0889314e43da84490ace134c1e880cb0dfd182630481f503d21aca304c69b03d61a8a303c1eb0e9917ee03283348bd717ac0fa81e90f3117ae39681eb0ea105f625b8443092e10741f384ad02f90f9e1f385ea8be7016c19645eb934205ac4e74021895a00821f3c17f02ea251203cc56709a20f9a016c02d00f10fd6040843f096d052e1fa814a8aab155414c40cb80ca026406545df8536069a074c09901d1112613b87870f1a150c05a83cf0b5a1edc23f852b0c46159c22445438f0e07fc3c640e9858e159c26980cb88fe0fac07480cb0a850cd604c8334882302d42084525818209520bec44302f90cd616583348a271ae40f486ac86c307dc0f6869a812b0b1c269809485c713dc171848f07a203743f4882303fe14ac2b38361079d11de141851c83bf181c28985251355005e0ef8016854b0edc3b44047808e177c23b805481d703ac15245e9825601f22f3c5e710d606b444545e7838606c44a745cb83d21ecc3c187890f1e1c0409f81ff07c625d2292c223045e25da224c4d30a7908d604c8234802f172c22480170a4a07d435645cb802e149436a4017818a005c21f855f0a36172c224852503ea04cc1e0876e8b9711242928017018a10fc2af851b100a0f0409945c787822012292c1f90892005c21f855f018a146c0fb85250e9916c614581948b0f0fdc1cf444980b611220bec17d031205fc424457d8216095229ac0b5079d14963a883c10d4505f64d0817d10b90c062b9830106e5144e30388f089431824250450f920e06b447a4449802e11041964413813203a200bc4250192005a1f3c3e70a850bbe0608252842b104c46d4017802e077e0958448802f005c0e2802d038602fc10a81df093e221c0b5850f0eae01f4468812d05dd143e0e181c5017e127c0b581f90e8e0dac46844df825a01f2075c13d0be620f410f885681d303a407a80ea8967188425944bd827a07140e181cf082712ac46843df87f213c204ac3e507be0254209433587ca0f7c2c380ea84c7208437483b71039005e064807b002e098c1c9839d097a157c0e7803d030e1ab43b783c10a421dd2131c0bf073a01e40e784bd042a061c036803d00fa0cd41314173830e05cc4a444bd8aae2612254c1cb0366222a12ec25d00061f0413586c284bb097413b825f0d9109763f1825d0dd100960128a4d094e292a1cac75705df0da43b742638d5a1d3c131873a826704cc0fa81f7101501e61778394802f01e402d80168893107c20e844889432674475822312e5108e356877507721d9a17bc6ad0ec20ef43b74017802e107c20e842305ee112620b81430941108e00b80bf00da01f409282910abe108c28d4317869a21ea0a9c193073902fe0a981f903da07dc3924079817e00f403c855f065a111418b851b046e1ba4223c819077a2082218c80506d21fba109c3c10ee9054e109874f03d61caa029c0531505014602881528847139c16e439592ae06c443d42ef839606cc43342a58be6213a123c9a3039621d20a2c56f023e0512122c9a30366254a121c8050daa0edc3fd4237846e1b9c1dd86e2846f0f041df8816844f20140f587b2844b0f043d9421383ea07a43cb42118782000a102c3c10f2906f60de84ab095224ca0dec92f094e24b20c6c09d09aa08da0b7c55f0a41054e1238164807b00f42548152807b00f44d44153894e26820a2c2430b620bca03cc12d083e107448b807881b70b4410940bf88920cb2050c57f00a9022e01c805b028d01e603c84a08103157c28d4017802e02040e4898f08920724529834b14ad021603681e08103005c52e81c711b5005e0428081002e157c28e84a705f6022c05080bf04e209bc37440bf800609f436140a190161f2413b86d4811707240e588ae8103021400b82fb0abe14740408991130a26b40d7818705de144c4ab8751101606540ee81588103157c28e855d0aa20bec04581af0102179c0fc81ed014202fc0ee805b033102fe3bd82c90f3502864f389f9044a17aa040c08b035e15742a882fb0102054c0c380a1042a279a040c55d0aa20bec0fc81f70101022e2af851d05f6108c210855d14be29042898187026605140018217044e28d4492808b0bf6084405f801f01b60a940d08159101607ac3dc415983f207b43cc41338eea07e43a840a182ea061c4e240178b8a005c22481c9039622cc1a58524811f26541ab8874802f005c042c4470b89005e00b855d0aa2) (q (ReplayFast.packedGroup 6 0x150c06683cf0b56169c2c685a101c6070c118415980ee0f0404387b3092a1e7403f80dd0dfe1e0404c82c704ee046400b866909261244333842f0aba157c54c828105a2052439480e70f1a04fc066815909ca019407185890b0a168c2cb859d046203440fe860d0f5d05663c087a500221354470850f0366152c479414d86720f3203fc077010e01fc11284950a76095c24783c10f6e1bfc3ce87810ace0f44202878d05c214ac0a687870a8610420a6c01700ee021c03f822509220f0433484930cce10bc3c084950f3a1bfc3db855d05020524394813f0172035c24583370f5e11fc197899e81730efc3d2407f82560bfc154807707821edc03f8780810f03140fc81ed00ee021c1028798810f021c03b81ed1532037416880b900061c0c3c88099019a01ac2b8836f07c6019407240b9818a021c03b8a9905a20aa429d825701ba07b405c828107821e0437f878d0f0e150c04c8119019a02d41e785ab0b1a019407140b980ee07dc0f683c10e51021e03b81ed03ee128c00b855d091e187c043872d02b21ef409582ff08f615a4154800301721ed406783f90e060fac20983150b1a12cc3d840cf800601dc3de80170f520fd4278809d019e24dc1e8814d028b039c01640b98a76000c140878b02560bfc15482570f7a15a41de87a901721c0c1b7818a817315a41e887910a5602e43d683750f6214142798402810f0314043413393f206c446e40e788de069a067c01109b224da043c07703da07e4043820481370db43c9408783da07dc09582ff05520f0439487b7050211243c04077892e01dc20b808701361b5437381f5095e1ab204dc087082e01dc0fb81f90d4612bc3694087818a026c043841700ee125c00b8805092e208413e856f023e134424b868d0f7e04cc276855105520bcc2e0858d0ac20fb42eb871d07a60fc403280e7019e207a099c497046d026e0628087082e01dc24b801710421a343458823100a1efc16281f504fa1dbc11b805b0772206c0c287e1028a053c1458198810f04cc122812d04ca005c24b8133048a15840fc81f7082e04b403684af122e0234376874900b2021c04d81bc848b134409981f9082e01dc24b849f002e1a143f687bf048a0b7427683ed0aa2175c38982a907a60fc408c87ff019e0cbc23e836b00ca039c2c5835a85bb07e420b807705b904ce0998125153d0b76403819b877e1fca099c1f903ee105c03b801709a2031424b861f0abe1c4c342874d10120b343df847b100e1f1c16e8277077229043fc861b0515049e3ea812714e6095c05a82e2825307140e1886280ff159c03f40c387ee04ba03fc4d3019501de24b855f065601b403b80c30dd2105c36a81f50d5a016c204807e82430ed437240c3892e105c1e080c9026502562ab854080ef07dc0fc809500ee1abc09486d680ef02540fc84970932127400b855f06ee04cc1dd86bf018607e41bb80950abe005c24e84990656125c09983bb00b601b4145812100ee1c5a090c0030266016c0fc801701320ef43fb84e50aa2158c0cd854d029a1872061c1f906ee02542af8017093a126419584970266127c3f883bb06da203c30f847b101e04842ae828b0d7e000c1de82c90fee030c520880301ae0b721ddc5fb076e1ff21bbc53b065602541bb83f2831704841f1818b08250dde0fb8281077a0edc3b181850ed1025620784150d7e125c195806d03f2103c1e08415093e1b341b681f70d46016c04a828b0c1607e400b855d0abe03841dd83b50d9e1b44272855106ee158c16b84cb0a9a0a6c2548526812b1b6436080950c1701dc34b4415881e14ec1f9c1290519035e1f980d6881f07e40fb832b0932127400b855f0782103c35185fb076a1b42207c28107760ed435381850d511026081840f076a08dc31186e48657102400b84d10f7e0c2c186805b0655102624b801709a21efc204869103ee1952204c497078218d40fb862c878f005c248862681a30cbc068852d082a0f1c1b881fd0c150df61be84088c4f122c25b462581820ddc12a805302610446088807c8c4315742af820b0c420952311c3770755188608582a68a9f13a428d43ed8aba0ff4272854e862b0fb418a461f88ca12122a8c55d0aa1158e2b085d68aa315442b0c465090d0a06140853a810f158c2b080868c3b246c253891881af0dec06b461b82b6030406984c904a918361bd84ca8bf7056c2c7c0c104aa034c188c13b06221324217451f8512147a268c139026e0212122c4970932005c243418586ee034a0c1c60d030a060a0bec4d1048901ae06287b4802f005c25b817d00d6005c24b84810d7a07a406486b0874b09bc001417d82fa01ac00b8497096e110424085f3074a07ac0f48752874b1e6c0fa872e82fb031400b855f074a163c0358017092a12dc24080c902fa07a43b983690eb505f60be877307821de2268c1c509a1163e0358017018a125424b84b709021e8c3db83690bf6163c3db83c10f7917ee25b8481092e05f439744d9813a026c37a406b818a01aa1fac3f50f52136400144d193ea06b44d143f589a613443bf416786d21ad2035c01707ea03240358017092e059c2bac6ab03d21ada0b3c01700d6125425b843f0886059c0f486af0d4a0da434e84d3134a070c4694167892a125c34d81670d6901ae00b855f074a01ac00b84970aea17ec303c61b03d2) (ReplayFast.packedGroup 6 0x20e041815d11a206dc4d141bf80d607d40be41bd837a0d041a68a62837b231419e88c882f30f9c0bc419b8ee21d941dc86aa82630124098419990ca06ec49c418d914e05c443f418b888617720c2c34f06aa284a0bec39506de16520bcc963145205c44dc416783de1e7a0aec08313e9048609081ef03f61eca08cc1190e9905660ac86af076a1aa20acc3c1054905361db8766828b0ecc3b24083828a06e4041414590ea06fc4a94141805606e40d24133839a06d443e413188a22a0a019c1790065049e0f58726824320140f88794823f1d0c15786f082331dbc0f987288197132406540f9848e071446881c3048d03a61a28a4881af035c1e740e785c213dc12f81ff0ab216b42db80e5879e038e07c829681af16942d340d1856a0adc38c40cf8b061812023c0470941032e0488380817310fc241409d825a050a046c263011a0484373408d87820ee440d4087889e0c8a03fc06f06c501e61bc83aa80ef0aac15f82c10e2101ae218836f06d61fb2033c06d017d008603b8067004203241b085128043031403b80670192182454c80170aea052403582d101ce182454c82d101ba125403c812b0926008405c83e70d361a5435083e3033e27ca035c07700ce1254064857500f2182400b81490922122c03583d101ce05f203cc16703d20da4352406b80ce01dc06486090a7601ac2ba828d1532124424986090256008426b80170abe01e416d80c10c42095409d8311085e0c340984079802e0b6c31083b50c0101ae35d81e90d5d019e03c806b03d2021c03b807f011a02fc39a877502560bfc06e82d100ce0aa43788743023202640cf80cd00ca038c2c28597053214b418d876c811b01e403581eb010e01fc04e80dd1016171c046807e813b01e403581eb010e0274065809d00fe01e4035808702560bfc140815905a20aa438f87e30fd6000c08c80b5033e03340ff82930b6a05041838814813b02742c3807e813b01e403581eb010e031404e80cb8b8e202a04ec0c500f2021c0ac844680ff01e403581e9010e01dc00b861f019202fc39a814900fe0f440a2407f80f201ac0f480870eea1ddc26982c90ace032c378407980ee005c248807900fe03242f5853b01ba0f44073809c80ff01e424a806b03d201dc00b807f019217ac37987590a762a64001828d05520264067858705a21dc43a2806507c6104c1b4819f019a161407285970aa9033e329865504d2124c2af80c505b61dc410583b70c4a1da2055c491091501fe03c849100d607a403b80170006004411a83c7019217ac3798763029204ac54c84d705a21d140cf88e1038a24142a683e9120501e61e380790b0e01fc03b80c90155030e13b8730817302cc2a6817c816718444c681af12a502ae1e0860680f301fc03c409d8172122c0164079818a01ac0f583c1033501ae043807700d61ee404e870100f203741e0808d044d01e603b806b010e005c2b0809d0e021ee43dd847f00f2019c1e880e70f06134c1ef813280f311fc3cb811f058a13d42de85cd00f21e9c1e083f9044d0276043807700d61ee404e87bb015602cc061806681670f042c38226815701ac04380770f720efc3d3409d810e01dc03587b900ca03a43c1406b80ee005c2ae84950922027454c82a901ae19b433587a104d201ac06e82d10e06000c3c881190132033403280e30b0a165c2ce80b30f52139406887b107e202aa059c3e902ba1ec41de87b507de0e7a035c0d7013a2a641548491092a01dc00b87bd091611fc03587030006033c30b83f90f6901ae06b80770f7a019403581190165035e03f809c8173054c03d409d80ee005c1e3809d0f3201ac336866b04d212543d0849101721c0c1db83bd0f5a1ea41be83fd0f620cdc2cd40b9892a1e841b48573023e0b0c1f1831d0bde14c42098002813b0f1c24a8077002e1574093814d0ade047c13e83c101720bcc04e85c10b76161c2dc85970cce1e7433486ff04d20ff406b84e50f5e154c06882d30f1902e615e86f5011a1e0204ec27d023e15bc17985bf0b46027404680b8813b124424a86f90dfe1bec096839f09ae0fbc19b86fd065e1bd404e818d002206b447f414d824e1bdc1e0808d0f29049e00b8119030a15bc13e82c305e617042c683c10316161c333866904d20b0c24884950aba049c1e983db0f5e02ae1bd80ab0299062e06280b8830b0f040628794816712543d08369016504460818110824f104c3c040b3866a000a03fca9500cf01fc0f483c100ce032439940678782049c29d815900fe061454c82d10552125406e81e905ca123c2af82810eaa1bbc3a0840500ce046404c819f019a019407185850b32165c0ec829303fa12fc0a780b304a9056609380dd00fe07a4043853b1532095c15482d107821dbc38e87d50fd20a040cf80cd0fc207fc29a856d0525049e093807700fe0f0429d8159030b032414641599532125424881e9002e157414081490e661dcc3aa864d0c9e134c134818507a2039c3a0819f02b2035c24583370ed611fc29c415989e205620c2c7730ace1ccc26982a901961bba093c3c100fe07a40438077002e187c3b7812b05020bfc3f082a90faa06141e8812701ce1fa40cf852910510616043882309a6159c065871c82b325640e1889880ff01fc06e807707821bfc3c0811904ee0b1c04c81590f0e02d454c82d10f1a)))) (q (q (ReplayFast.packedGroup 6 0xf404584b700020c7c20b809d039e12ac01781f5048500be02f802e80f3068c24c83fa800300f4036800103ce022c19280a90055000601e80fd009600040f281d10abe021c24c8017047d0096192808b004a00f40c881e5011e00aa01ec08b007a01e204bc1ed017e2a543944079804a025c12384b700b602dc25b8025012e091c02d86ad029a009404b8247096e016c05d8001017a038c3ba80790195038e286828c8177016c01280970002091c25b80ba8123086404880d281771ab405d80e30122034c3b383b7016d038e12a82190a02108a04bc19100a5009602d8115063e009406789df014a024402980e3012e03f4025830d00b2007c0d0802107f5009608a80e30a76091c0de84b704c200943ba802f078202da08ac05b064a022c08a812902ae26144be834b12fd055e0bf8a4714960d2c527412981160c942b5818702f6265c1a589a0822b038c062803681c7016c071816f02122aac0f789de81c7022c0ca816f0a7612dc071808b0a76065425b806681fb04dc00e800080f313fc03c40ed89c2139c217403d897a00f205bc0c50edd02a618f808f800a057202fc14d0edd00de0ac819a805f016c3564001851600bc1a5802f00020a2c18b80fd005e12ac1458437048e00d402f834d06060e0c1c881c1025222f405b80370151017e2e485790386117c2268886805f000407e828b086e091c02f89a313a21134017845f0386085202fc325038a023a000c05f05160d2c00040cb818a0bda057c45309fe0c8a000c0fd015e000428b8511138209a44e94001815e03f402f84a7061a012c09a8039003e0a2c21b8247089a117c00081b30a2e14441c880cb120227dc07689e481970c9414040af81fa017c2538247051610dc2318001064a0e14057815d06ae0d4c08a88ca815f0a2c07e805f094e091c21b846300020e3c1c48391070629d449880af0392296a000c603155217fc246805f061a012c09a8039003e03f41458437048e0d5c18183431106231c000806303aa224202fc0fd051610dc123805f13a211340658157005e11820abc5170a2200941348a78819703f402f89d1089a0a2c21b824708be00be3018aa9086e23440178345060629bc05b8383070a0e3c538820914f1017e145805f069a221a02fc0fd09560c3402581350072007c14584b7048e0c941a68437089a117c3018aa90bfe12340ae80b700c6017c44b81e103aa1cac0008193060622c41c1838502ae235406588ac85170c94025830d05260a544f68139118a070c1458998852b0c9414981b111890a4e19281c5039606cc447832500960c3409c886f051700e400f828180c60572134c1930ba103f619280fd11b603f446780fd0696230a123c325048e09a4129c3e704a60d2c13bc27702ea05fc4a54277935205ac4ea426982d20e72132c50104a9091e0b485f5048d098e04084b484bf005c30f41a788d6069a123c325048e094e129894302ea265a129c17f02d62732123c3e7069a091c0bf816b1109091e1f3834d10ca09160ba8878848301bc0348338847f0c3419080bd07560dfc217423981ee24fc0ba898281ef05fc07b41fd898a07f211bc55f0969069e2fe81a700ba074211ac549017108a604b80a4844701b40e8421f80de088a068c52d01a10866284852481cb03944cd40cb8792032a067c0cf03cd04561cc8208801311c41e5833a800f0ea422583050a220e1c25d82190012001c14a85d50aee174c2c885ff0836045426d42198976112c21c83a90a220c242f1857b0af20eba104c4c507920e020f9c221045608bc486411d823a087c1148a36823b249c10c891481a304741ec81f304120f0a03bc2b100ee03443874177821205da060c0c10a12029412a815b052108ce1d08207888a0c620dcc1b90dce0dac36e41b986d217da0b8c29104a501260248162829f008425a4031856e00c209ec283025f140429040fd81fa0d341ab8a7681fb29ac1a88a6681d310ac212848a81cf039c52283411485039e1a680e881cb04f40588a39043e24a2071c1d1017d035e21584250905033e06989de816f0c4c1a9834d0692235a04fc4410bc100c612f81ff0a56159c26980e50b3e1864119853d006216cc0dc82068063134c295856703fe097c07286190a7a11d429f83d309ee184c28c84330b3e065c119803101c6035c16f82390a1a16a411f81d9079e05c422680fd016e039c24784a5013e033c09784b10dcd04be0a7813d025e16c2067c235025e1a8a04fc38d07ca027c067845e846b12c43b740d784be07fc06b40e58b26165c0724231820629ca113c4eb09c610ba112c269096907f6187843f03f9088e24a85d8840b01bc1b341fd88d210ba0f9c571063907c61cd841d0959048e091830083df0bac28085648357005c25a40b1816208bc110890e834b21dc11088aa816323a4111897080e3125c058807103c501ce0f18a8100e60592038c071035505de26184c10ac905b627e84fb085d0486270851a81eb03d40b6818102ee24ea07bc16b02f6270a077c41d01dd03d650381a512b9035e07b80f501ad038e2df85bb0b52165c0718240813707c404d411982420462015c02d005507661358534829714cc0a541bd8a120bba029c45700a505b64dd816d12cd06960b889b282bb23040de834b06a20cfc45f41418a2a145c518402b805605040d281b71151) (q (ReplayFast.packedGroup 6 0x6c34381eb02722764051825700361a1c00481eb027604e414f80d50c8a046c17885c1017a1a2420080510cfe031c00d86870c8a046c33e800905ca007409b80130c6e029c05a809901fe075c47c40a38012006c34381eb027604e4052819f0d0602f414f805101aa1a24063867f0c8a100408d867d04b2028c2e082f0814b006c343813b026e04e44d889e113c608ec33f80830d2609f431b40a380120b9409d81370272096451989bf13c608f40eb80fe810704ec09b82850149014609d813702720a8414f855b0af9006e17d801b01060a1c212842d09de0144552863d059a00d2028c13b003a04d40098aa5014e014401a4083803618dc041869315420f043474083850e0bea00dc0350036002409d8135026e04e405982a1053e156c08580bb04aa020c32b81510cfd020e0048083059a054431f4083827604e416682bb0c9202cc31c403180620acc1638640806319c415c863c8037006c33882bb0cf9006e16482b30d050026268800880171a1c15d8680801300242158425090e033a004c0d1016e04d409c80090cce0e7c041854d01d1002600580d10062002432f801b085603c41f183e107aa036431d400b816e04d409c802d01d215341cf8667001618ec03283e3112606b443b400b8012197c09a8139005a02dc074854d073e199c0688031003610ac05186590672002c0a5812307aa199206cc66f0cca028c19c814a81a3033c068866706d2028c33040d1816e0d7407440cf826a04e401540b7806200d609a8139006a0224054c86d03622542044c1ad0386223201ac135027213e2018c0090cbe0af432c400b8012197c137862e8013196405480cf0cb618bc044866b04d600d400580090cba07fc01881d90cde169c16a85a10c7602640cb40a9819e196c01a80090cba04ec09a81390cb207fc4b789e1035a27ea044c0890c8e04d409b80a88113033c32d80090cba02dc0448658816f03440b480b70cb1034e09b89b481a305a4067865b0012197432c828d0111033e317813b026e086433180cf05060ee433540cf827604dc118824c811307fc06740358012197432c82b5056e00d4337400b8cb2022433784d30cd6002c14380b68017002c203863a819f04ec09a825b027e25b205bc647027e002432e813b026a04dc141865b03fe24f44ad817512ed0226005803581ba18ea005c6590c5e0384266813b003a04d409c80130132029c05b800b11c606c4430400b827204ec2668135016e08840d68908801304ec09c80b30c76196400480990c5d002609d81390166033c174829f0202043408782a105f2002c33780d1026e042c2ad82550cb618ec32c82cb017a19941ee800880170b9c009808880131964315842d027604d4212801b026e004c4918927121a239c47c800909de08cc101820112420a1c48f83310666191c01a843d0015034631d8659059604ec00e8135002618bc053809903e6239a067c2d1026a04e4074802a817b037c05e40cd8742099a065c4fd08b102f609d81390a6e0a9a05dc133033102de47088fd0442241a059c2cf013902be2f380ae816309cc13f8002815f275c4ae81b7113502a61438194814b1404127409d81aa0a7a04bc04b01e9024e185830d064d02461248164811f269c4ba82171301022e0d288d8810f0a0c280825102062982028c05104560472028c05111ea08744724051843608b44bc4025887e0092027c28d0a75012e07b8173047100be017816b048900be442817f10c9003e05880e480030004028802f096a157c28d843f08ca0c34007824702de09a424584950926119407685490a9604e4325839f01660da4326402f809e02fc01780510002012c0958a990a96146c0a180ae809f0144017800f0002012c0f280af0a36152c54c800100a2012c00781e500da07442af846502de021c28d843f009e0a2202fc46508ce1592028c00f048e017c0a780590116014405f408b8d5a1dd4328830d025614ec03e828d0b5e0ee4048876680bf003c02884a3001e091c1b081ed012e0f0439640518042088a027c3210a12163a017c489000100963df842f08d62a02007c05b00a601b426f800e8023008422e400f8022016c4ef812f0096000402c805b0022014c4ef845715260c3401083fb001e17f40af80a5096a007e04681f7006d003e4ef805308ae0684031800f009e08a406740118002016c029807900da277c02584571526179409b830d08320144124801f003200bc1fd85fd01b2045c095812500be013c008809303fa0092008c05313be092414880270022153c244405f8096115c549805b00a2014c03685e5003e000400c830d026e277c1248079005e0fec2fe80d9022e04ac02f407988ca11ac1fd405f93be092409b823f087e009201ec0270911009628d8290803f016c4ef824900a601640258457152604dc000830d003e01e401783fb00c6013c20b8024805f125c01080170c3e03b428d402580b6277c029830d0096016409b801f0492115c028825700da0fec0ce81a100fa04b40928027004a00bc0fa81f9023e0dcc35687430de216ec1de80cd0b2e1d8414c84cf0a5a1db2017c0d306e20c7c01781f70e8e1bb439f86a3077a0db40668749099e03443a5402f8e2a1b543f2802f077a1fd2017c2b9099e200403280f2804b009440281f70e9900960fa81f90edd000604580f9004a) (ReplayFast.packedGroup 6 0x42011c4b70882032400080cf00a20a3c011889b00c6039a011c4b70192014425c86cb09b900860c68868803f13a418c401b8d3a1a8c13886ae802f01dc16182cd05721f9a009c001002e004c0e681bb1299004e0008012802f000427c4015800227f444d81cd12b9004624080b2801f03f41a6833d1141003602f8486801302bc28d4001801a12dc006807b00b6000402b80090112003c062813d0a7605840a9802b003e02ec07c807f02f9003e010807b00120224006805b000208140078393073a03e40e78095030e05f2007c07b001202242f480690042016c0008205001a015c0a9802b01f2055400f80c502f900360128011002a152c1318025002a152c2a68011018a01ec02d85f50012022406e82d1027a0354107801b001e003200ac0150911004601084b500420094008807b00b6008c16880570a76151c17380e500ba069c2a685f50002005c102839f005305f40414023801212d405f4017802e00bc0bf8175036224e200bc031035a070c44a4015896a06ac055400f801e07b43b780650de1003e37580650e51003639181ed0e6900260138009002e003c010801505060032007c07b01920e74007802d0072008a00bc00f00f60324244839d0059002603d800f0192074c00482ed004a01b41fd808500ae157400b80210052058a01cc00f05da00942a3854b01ea00840f18a8101ca04141248a728053029400e82d9041603da011c0250046151c014400d801e0324006802d004a008c2a3854b010200a617681e315020134048400d8292051c20e8017001a05940f1402381de097c039401f805e072c13b400f882e007c00784b6803f0324007807b000201b426f8075037e001407c85cf02b9005624e8060801f0324176802508d600f42a3800f05a217f400a8019007203542f880db002e03940d3809100ba021c2848393003d003e013802500da003c05682d6801f032403685f1002e0744012803d0a8e0bb407284410886107403880d50a961534014829b05a6011c2868501051203b44ef80910306010c06c81df001e008c07584a100aa15fc2ed4047819201c4148804703ea07dc09f8715011e0f8c1cf8804808f032403681d105da039403880470182092c071812d003d019603283e30115011e07689df0122142c06c83a703be008c02380ea80e302a40fa81f70f9100e60e9800905da125c240803900e1024e0008326812303c40b2403981ca03c401c816480c3074c0048021093202dc04940398a0e140c04c4033816a0202018c955036221e2014c29d00c217f2012c0250072173c0a4839d088600c401980a1012202740e58a5d00522952050c85b039620d204ec8bb005222ca019c1c9038e20dc46d8887118a00a601981ed0051024644081cb1395017622a80908083027424240318062009401c85cf0292014c20e84ad065100e601280410be500c60368031004a01ec26f85e90072063c000818b00ea12dc0df83648063009402e803100f5017602e84b7038e0724012806d11a2137c2f4807b031e000403a81be80bb0094022c44301920522012c0a100ba011401285c508d603fc1964025814203ec0e385c500ba11ac02280ff10de037c05080fb038e01742e2804510ea0c94437802503ca0cf40028872804b000443c88750956002c0ed81dd08ae056c0c8802705da0094435852304b900960bb802481f702842e2805d08d6011407d898701ff1104013848681f70284436834d131902860228027014102a639881f90e6902860e181c1008a22ec03d805b02fe01b445c84df00f6000403a817c813b02bc04e408980b602fa022c04500f5017605481af038e219a022ca9900b6000402e80bf0716011404481af038e219c43a887101760d7c439408980ba2634436898903620d7c4a880bb1315011607d80fe805301142268189005210dc050845e80bb04040e181c50382022445e84dd00ba17a2080c1c3038222ec03d81c1011205fc0e180bb00b602fc000821f01fe22dc45a835f117103fe093874680fb041c089807c81f707d40f48792810703ec0418963036e276a07ec89f14260d0450840f78c1e0a8207ac50108ed017e084805e81e704240f740f1821220ba076c10907fd0276084809c81cb04242b240e38212045a070c0e101c61d7c1db875c81c70ef40a240e18d4e1aa41d886aa81bf0c4c1934007886a001a06cc00d05e903562148421090d034e220848681a308bc00140cf84ae031e29d8260817b02f437083b50db502f61db85f88177018c23981a88127157c28e40258126009205bc09301d902d604982268167024c11240af812605b2053c0930b5d029604987be8147024c0af409d812614ba04cc093085d020e04181ad0745020e4a981b110e901461478261015d00d609d813704c900c60c781f0803b13ec090401b83ee172a005c00b0069004e44481b510d1002e009800b01ba006c09d813900160ba400e82bd0ce10076156801b827604e400582e90d020acc3394013827604e400582e9006200d2005c0350026006c09d8139058a0b34005809d0c85004e00d813b02721a1c00982ad05861a0c04e86448027002400d868703d604e40098657003a054433f805108161a0a00ec00900361a1c0f580d280270024216813b026a109409c867d00261a0c0cf89e112a207fc110867f13d6020c27740138012))) (q (q (ReplayFast.packedGroup 5 0x1854088812b0bd21034013801c801b005c0058283152a0b9c00480110c2a044420b812b0bd2170c2068069048205f423c841f00460e6c129400b802e002400882890a02044402c8035001a173c192800b003e01bc1b38013040e020200fc009003b0014015400b8016146a006c289002e004404980230a020bac006401b89d202e200bc00905220b9c30a8111025617a420680690482001423c841f073600aa009c46d093600ca007c06f0bd1002e222801f013d000e001801b0026030c3a84009818a00040228017001e0c9403f85cf0022002420b812b027a17a417f85c300d21374244854d005200840bc8341069e287a004c00f0882044400b801100161584004400b801600d406b854b0512148a004c00f064a005c008807d0882007400480cb00760104233848901e60c6414484e90a45002609b803702620024242401d801e1104008807900fa005c2688483003a0294004400f8126003a00bc001073a0134007832500fe0044017843b051a031c00b404d801e00440228441006e121a006c00d0a35011e290851b05120bac0064045808e013402288a8809b0d4419f88a0808f228c50e8347145501161a08a22806f109c03c84ac805f00dc0468179008a00bc1b5845b1025011645383411441010e50b88a7069a28a2012c11902fa01ac012836902cd00f603384de807306e4035827902f900c618f80e0805f0db405e402d8282281c2888a0a801b10fc006402788d2090200cc3c9072e107c19d801908420e02012c1fb0135005e00b8a02801f003c07e8a1d068a228a011c02311520bf445140238046284c1ab8a2a80470d441a68a18802f28041a0889a802b27fc1a6889a802709f41d24009815e00242a280e4802312dc022807b002e185401280131532002c25b80c9004e00441eb83c50546082c2638023005a098400a402384160a2200bc025096e004c235848b08820c9c25b85810bda0094009846b091608dc1eb8615022201640178a990016032401880230072014c03680ad002e0a8c0d080a2807303240b8402f804a0004507889d0026009c05d83411419009625b802f004a16040748031846e0844059402f896e00942a58262805b08dc28f4025804a01ea001c0b1000609b413a86d68007000c13f827b0d81009625b84b50222125c06481310922157c02c802d064a110424580c5075a00941468097006d00b625a8111092e032409884910abe0004016817104aa17a42ef8241001e020a016c0c9009e12d424884b70abe125c064813100b200b42458493004500b60648001004a033c146889b13fe0d345014025822212dc064817104aa17a409d80a7041a) (ReplayFast.packedGroup 3 0x11a451382350a45002e0028a0300460a4414485010022011a002c00b0a76004400b803d0022002c00985cf064a005c0028075040a04642af813106de148402582130d59001600880090016004c2e78325002e01f4002817d00d6009402581fb00da0fec024855f0876148404640178026173c00580110036031429d8325002e00e200dc03b113625741a78351140a282401f80cd1216148c01680d11415005e102816f0005005623480d28027024c00580090022005401180430bea11a400982410302137c2f48015000605f4011816f0a46081400d8030802721a41a68960801b11e4004400b8012002c173800d0b9e)) (q (ReplayFast.packedGroup 1 0x289c1198a2d000e28941cb80190631002e001800900220052001c0930046000c2f48069001e0032001c093000a002c0018257114600240088023030a) (ReplayFast.packedGroup 0 0xc900f6000400580051456000c1928a291436228c01d800906b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14684 : (runProg 6 (evenMask 217) (s14684,get4 s14684 0) p14684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h70 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s14684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5744,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1238,(R Z7504 u88 88),Z1238,Z1238⟩,(R u63 (R u15 Z2417 15) 63),Z3794⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),(R Z6921 u70 70),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104)⟩,Z1425,Z2790,Z4470⟩,⟨⟨(R u79 Z742 79),(R Z7075 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z1657 u88 88) u128 128),(R u127 Z3051 127),Z5099⟩,⟨⟨Z985,Z7234,Z985,Z985⟩,Z2134,Z3359,(R Z5427 u90 90)⟩⟩,⟨⟨⟨Z35,Z5869,Z35,Z35⟩,⟨Z1297,(R (R Z7543 u88 88) u116 116),Z1297,Z1297⟩,(R u113 Z2527 113),Z3878⟩,⟨⟨Z483,(R (R Z6951 u70 70) u88 88),Z483,Z483⟩,Z1495,Z2855,(R Z4925 u76 76)⟩,⟨⟨(R u15 Z765 15),Z7120,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u100 Z1799 100),(R (R (R Z3122 u108 108) u116 116) u128 128),Z5191⟩,⟨⟨Z1063,(R (R Z7275 u104 104) u116 116),Z1063,Z1063⟩,Z2179,Z3564,Z5486⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6750 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1364,Z7641,Z1364,Z1364⟩,(R u113 Z2573 113),Z4142⟩,⟨⟨(R u79 Z557 79),(R (R Z6994 u70 70) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1513,(R u113 Z2940 113),(R (R Z4968 u76 76) u90 90)⟩,⟨⟨(R u22 Z876 22),Z7177,(R u22 Z876 22),(R u22 Z876 22)⟩,(R u38 Z1928 38),Z3201,Z5254⟩,⟨⟨(R u22 Z1087 22),(R Z7336 u104 104),(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R u44 Z2261 44),Z3618,(R Z5518 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6884 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,(R Z7741 u104 104),Z1399,Z1399⟩,(R Z2671 u36 36),Z4338⟩,⟨⟨Z671,Z7038,Z671,Z671⟩,(R u63 (R u15 Z1569 15) 63),Z2992,(R Z5034 u76 76)⟩,⟨⟨Z964,(R Z7205 u88 88),Z964,Z964⟩,Z2002,(R u127 Z3260 127),Z5295⟩,⟨⟨(R Z1176 u88 88),Z7412,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u38 Z2362 38),Z3697,Z5647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1273,(R Z7510 u88 88),Z1273,Z1273⟩,(R u127 (R u79 Z2443 79) 127),Z3829⟩,⟨⟨(R u65 Z437 65),(R (R Z6932 u70 70) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1441 u76 76) u90 90),(R (R Z2803 u86 86) u102 102),Z4706⟩,⟨⟨(R u79 Z746 79),(R Z7082 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3063 127),(R Z5112 u90 90)⟩,⟨⟨Z989,Z7239,Z989,Z989⟩,(R u44 Z2147 44),Z3454,Z5440⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6343,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1305,(R (R (R Z7549 u88 88) u104 104) u116 116),Z1305,Z1305⟩,(R u113 Z2534 113),Z3886⟩,⟨⟨(R Z507 u76 76),(R (R Z6957 u70 70) u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1500,Z2875,(R Z4931 u76 76)⟩,⟨⟨(R u79 Z788 79),Z7136,(R u79 Z788 79),(R u79 Z788 79)⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u63 Z3127 63),Z5218⟩,⟨⟨(R Z1072 u86 86),(R Z7290 u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u44 Z2191 44),Z3575,Z5492⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6757 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1376,(R Z7660 u104 104),Z1376,Z1376⟩,(R u113 Z2577 113),Z4206⟩,⟨⟨(R u15 Z619 15),(R Z7014 u70 70),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u22 Z1518 22),(R u113 Z2958 113),(R Z4988 u76 76)⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z7185 u116 116),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,(R u38 Z1935 38),Z3220,Z5261⟩,⟨⟨(R u22 Z1091 22),(R Z7346 u104 104),(R u22 Z1091 22),(R u22 Z1091 22)⟩,Z2326,Z3633,(R Z5539 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z6903 u70 70) u88 88),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1403,(R Z7752 u104 104),Z1403,Z1403⟩,(R u113 Z2732 113),Z4356⟩,⟨⟨Z696,Z7043,Z696,Z696⟩,(R u127 (R u79 Z1595 79) 127),Z3003,(R Z5054 u76 76)⟩,⟨⟨Z970,(R Z7213 u88 88),Z970,Z970⟩,(R u38 Z2032 38),(R u63 Z3266 63),Z5301⟩,⟨⟨(R u22 Z1183 22),(R Z7437 u104 104),(R u22 Z1183 22),(R u22 Z1183 22)⟩,(R u38 Z2366 38),Z3739,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1285 u90 90),(R Z7523 u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2478,Z3848⟩,⟨⟨(R u65 Z452 65),(R (R Z6939 u70 70) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1446 u76 76) u90 90),(R u127 Z2834 127),Z4724⟩,⟨⟨(R u79 Z751 79),Z7098,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u44 Z3085 44),Z5137⟩,⟨⟨Z1004,Z7246,Z1004,Z1004⟩,(R u44 Z2151 44),Z3460,Z5452⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6714 u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1309,(R (R Z7565 u88 88) u116 116),Z1309,Z1309⟩,Z2541,(R Z4098 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6980 u70 70),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,Z1504,(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z4936 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7157 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z1879 38),(R u127 Z3152 127),(R Z5224 u90 90)⟩,⟨⟨(R u22 Z1079 22),Z7296,(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u44 Z2243 44),Z3591,Z5501⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6779 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,Z7687,Z1390,Z1390⟩,(R u113 Z2633 113),Z4242⟩,⟨⟨(R u15 Z634 15),(R (R Z7020 u70 70) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1530,Z2977,(R Z5006 u76 76)⟩,⟨⟨Z922,Z7191,Z922,Z922⟩,(R u38 Z1940 38),(R Z3225 u128 128),Z5266⟩,⟨⟨(R u22 Z1096 22),(R Z7381 u104 104),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2345,Z3642,(R Z5575 u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6908 u70 70),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,(R Z7821 u104 104),Z1407,Z1407⟩,(R u113 Z2743 113),(R Z4374 u90 90)⟩,⟨⟨(R Z718 u70 70),(R Z7050 u116 116),(R Z718 u70 70),(R Z718 u70 70)⟩,Z1627,(R Z3014 u90 90),Z5070⟩,⟨⟨Z974,Z7217,Z974,Z974⟩,Z2083,(R u63 Z3272 63),Z5308⟩,⟨⟨Z1189,Z7466,Z1189,Z1189⟩,Z2380,Z3761,Z5730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1293,(R Z7529 u88 88),Z1293,Z1293⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3873⟩,⟨⟨Z471,(R Z6945 u70 70),Z471,Z471⟩,Z1471,(R u127 Z2847 127),(R Z4919 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z7115 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z1763 u102 102),Z3093,Z5147⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z7255,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2168,Z3536,Z5462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6731,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1341,Z7596,Z1341,Z1341⟩,(R u49 Z2546 49),Z4122⟩,⟨⟨(R u15 Z531 15),(R (R Z6985 u70 70) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u22 Z1508 22),Z2912,(R Z4963 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7173,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z1920 u102 102),Z3177,Z5236⟩,⟨⟨(R u22 Z1083 22),(R (R Z7313 u88 88) u104 104),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u44 Z2252 44),Z3613,Z5506⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),(R Z6826 u116 116),(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1395,(R Z7716 u104 104),Z1395,Z1395⟩,(R Z2645 u116 116),(R Z4314 u90 90)⟩,⟨⟨(R u79 Z656 79),(R Z7033 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1548 u86 86) u90 90),Z2984,(R Z5011 u76 76)⟩,⟨⟨Z940,Z7201,Z940,Z940⟩,(R u38 Z1944 38),(R u63 Z3247 63),Z5290⟩,⟨⟨Z1155,(R Z7400 u88 88),Z1155,Z1155⟩,Z2352,Z3661,(R Z5584 u90 90)⟩⟩,⟨⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R Z6914 u70 70) u116 116),(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨Z1411,(R Z7832 u104 104),Z1411,Z1411⟩,(R u38 Z2767 38),(R Z4415 u90 90)⟩,⟨⟨(R u15 Z731 15),Z7057,(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z1653 u88 88),(R u63 Z3037 63),Z5094⟩,⟨⟨Z980,Z7226,Z980,Z980⟩,Z2113,Z3320,Z5312⟩,⟨⟨(R u22 Z1197 22),Z7488,(R u22 Z1197 22),(R u22 Z1197 22)⟩,Z2387,Z3765,Z5739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1239,(R (R Z7505 u88 88) u104 104),Z1239,Z1239⟩,(R u63 (R u15 Z2420 15) 63),Z3799⟩,⟨⟨Z406,(R (R Z6925 u70 70) u104 104),Z406,Z406⟩,Z1427,(R Z2800 u102 102),Z4510⟩,⟨⟨(R u79 Z743 79),Z7078,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3057 127),Z5100⟩,⟨⟨Z986,(R Z7235 u116 116),Z986,Z986⟩,Z2136,Z3420,(R Z5428 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5870,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1298,(R Z7544 u88 88),Z1298,Z1298⟩,(R u113 Z2528 113),Z3879⟩,⟨⟨Z492,(R (R (R Z6952 u70 70) u88 88) u104 104),Z492,Z492⟩,Z1496,Z2859,(R Z4926 u76 76)⟩,⟨⟨(R u15 Z768 15),Z7124,(R u15 Z768 15),(R u15 Z768 15)⟩,Z1817,(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z5208 u90 90)⟩,⟨⟨Z1065,(R Z7276 u104 104),Z1065,Z1065⟩,Z2180,Z3566,Z5487⟩⟩,⟨⟨⟨Z88,Z6751,Z88,Z88⟩,⟨Z1366,Z7644,Z1366,Z1366⟩,(R u113 Z2574 113),Z4146⟩,⟨⟨(R u44 Z580 44),(R (R Z6998 u70 70) u116 116),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u22 Z1514 22),(R u113 Z2943 113),(R (R Z4976 u76 76) u90 90)⟩,⟨⟨(R u22 Z877 22),Z7178,(R u22 Z877 22),(R u22 Z877 22)⟩,(R u38 Z1930 38),Z3203,Z5255⟩,⟨⟨(R u22 Z1088 22),(R Z7340 u116 116),(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2318,Z3619,(R Z5519 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6899 u70 70),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,Z7746,Z1400,Z1400⟩,(R Z2673 u36 36),Z4346⟩,⟨⟨Z692,(R Z7039 u88 88),Z692,Z692⟩,(R u63 (R u15 Z1572 15) 63),Z2994,(R Z5039 u76 76)⟩,⟨⟨Z966,(R (R Z7208 u88 88) u104 104),Z966,Z966⟩,(R Z2025 u104 104),(R u127 Z3261 127),Z5296⟩,⟨⟨(R Z1177 u88 88),Z7423,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u38 Z2363 38),Z3699,Z5650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,(R Z7511 u88 88),Z1274,Z1274⟩,(R u127 (R u79 Z2446 79) 127),Z3830⟩,⟨⟨(R u65 Z440 65),(R Z6934 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1443 u76 76) u90 90),(R (R Z2804 u86 86) u102 102),Z4710⟩,⟨⟨(R u79 Z747 79),(R Z7083 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 (R u65 Z1695 65) 113),Z3068,(R Z5113 u90 90)⟩,⟨⟨Z991,Z7240,Z991,Z991⟩,(R u44 Z2148 44),Z3455,Z5441⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6525,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1306,(R (R Z7550 u88 88) u104 104),Z1306,Z1306⟩,(R u113 Z2536 113),Z3915⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6967 u70 70),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z1501,Z2878,(R Z4933 u76 76)⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z7144,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u63 Z3128 63),Z5219⟩,⟨⟨(R Z1074 u86 86),(R Z7291 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R Z2238 u108 108),Z3578,Z5495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1387,(R (R Z7670 u104 104) u116 116),Z1387,Z1387⟩,(R u49 Z2597 49),Z4222⟩,⟨⟨(R u15 Z620 15),(R (R Z7016 u70 70) u104 104),(R u15 Z620 15),(R u15 Z620 15)⟩,Z1519,Z2961,(R Z4989 u76 76)⟩,⟨⟨(R Z914 u90 90),Z7186,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u38 Z1936 38),Z3221,Z5263⟩,⟨⟨(R u22 Z1092 22),Z7351,(R u22 Z1092 22),(R u22 Z1092 22)⟩,Z2329,Z3637,(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R Z6905 u70 70),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1404,(R Z7766 u116 116),Z1404,Z1404⟩,(R u113 Z2733 113),Z4362⟩,⟨⟨Z697,Z7044,Z697,Z697⟩,(R u127 (R u79 Z1598 79) 127),Z3005,Z5058⟩,⟨⟨Z971,(R Z7214 u88 88),Z971,Z971⟩,(R u38 Z2033 38),(R u63 Z3267 63),Z5303⟩,⟨⟨(R u22 Z1184 22),Z7443,(R u22 Z1184 22),(R u22 Z1184 22)⟩,(R u38 Z2368 38),Z3756,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1286 u90 90),(R (R Z7524 u88 88) u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3858⟩,⟨⟨Z455,(R Z6942 u70 70),Z455,Z455⟩,Z1468,(R u127 Z2837 127),Z4730⟩,⟨⟨(R u79 Z754 79),(R Z7104 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1712,Z3086,Z5144⟩,⟨⟨Z1010,Z7247,Z1010,Z1010⟩,(R u44 Z2152 44),Z3465,Z5456⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6717 u70 70) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1310,Z7567,Z1310,Z1310⟩,(R u49 Z2542 49),(R Z4100 u76 76)⟩,⟨⟨Z512,(R Z6982 u70 70),Z512,Z512⟩,(R u22 Z1505 22),(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z4955 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7170 u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u38 Z1880 38),(R u127 Z3153 127),(R Z5231 u90 90)⟩,⟨⟨(R u22 Z1080 22),(R Z7308 u88 88),(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u44 Z2246 44),Z3593,Z5503⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6794 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z7694 u116 116),Z1392,Z1392⟩,(R u113 Z2634 113),Z4246⟩,⟨⟨(R u79 Z646 79),(R (R Z7021 u70 70) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1536,Z2978,(R Z5008 u76 76)⟩,⟨⟨Z925,(R Z7195 u104 104),Z925,Z925⟩,(R u38 Z1941 38),(R Z3226 u128 128),Z5267⟩,⟨⟨Z1129,(R Z7382 u104 104),Z1129,Z1129⟩,Z2348,Z3644,(R Z5579 u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6909 u70 70),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1408,(R Z7828 u104 104),Z1408,Z1408⟩,(R u113 Z2745 113),(R Z4378 u90 90)⟩,⟨⟨(R Z721 u70 70),Z7051,(R Z721 u70 70),(R Z721 u70 70)⟩,Z1629,(R Z3017 u90 90),Z5071⟩,⟨⟨Z975,Z7218,Z975,Z975⟩,Z2107,(R u63 Z3274 63),Z5309⟩,⟨⟨Z1191,(R Z7470 u104 104),Z1191,Z1191⟩,Z2381,Z3762,Z5734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5857,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1294,(R (R Z7532 u88 88) u104 104),Z1294,Z1294⟩,(R u49 Z2524 49),Z3874⟩,⟨⟨Z472,(R (R Z6947 u70 70) u88 88),Z472,Z472⟩,Z1478,(R u127 Z2849 127),(R Z4922 u76 76)⟩,⟨⟨(R u15 Z761 15),Z7116,(R u15 Z761 15),(R u15 Z761 15)⟩,Z1784,(R (R (R Z3118 u108 108) u116 116) u128 128),Z5176⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z7256,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,Z2169,Z3553,Z5463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1343,Z7604,Z1343,Z1343⟩,(R u49 Z2549 49),Z4130⟩,⟨⟨(R u79 Z550 79),(R (R Z6989 u70 70) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u22 Z1509 22),(R u49 Z2920 49),(R Z4964 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7174 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z1922 u102 102),Z3195,Z5244⟩,⟨⟨(R u22 Z1084 22),(R (R Z7317 u88 88) u116 116),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u44 Z2254 44),Z3614,Z5507⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),Z6837,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1396,(R Z7717 u104 104),Z1396,Z1396⟩,Z2665,Z4318⟩,⟨⟨(R u79 Z658 79),(R (R Z7034 u70 70) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1551 u86 86) u90 90),Z2986,(R Z5030 u76 76)⟩,⟨⟨Z948,(R Z7202 u88 88),Z948,Z948⟩,(R u38 Z1948 38),(R u127 Z3253 127),Z5291⟩,⟨⟨Z1167,(R (R Z7404 u88 88) u104 104),Z1167,Z1167⟩,(R u38 Z2357 38),Z3672,(R Z5585 u90 90)⟩⟩,⟨⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R Z6915 u70 70),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,⟨Z1412,(R Z7852 u116 116),Z1412,Z1412⟩,(R u22 Z2768 22),(R Z4416 u90 90)⟩,⟨⟨(R u15 Z732 15),Z7058,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z1654 u88 88) u128 128),(R u127 Z3045 127),Z5095⟩,⟨⟨Z981,Z7227,Z981,Z981⟩,Z2115,Z3325,(R Z5420 u90 90)⟩,⟨⟨Z1200,(R Z7490 u88 88),Z1200,Z1200⟩,Z2390,Z3767,Z5740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1259,(R Z7508 u88 88),Z1259,Z1259⟩,(R u63 (R u15 Z2421 15) 63),Z3800⟩,⟨⟨(R u1 Z414 1),(R (R Z6929 u70 70) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1429,(R Z2801 u86 86),Z4540⟩,⟨⟨(R u79 Z744 79),Z7080,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3061 127),(R Z5103 u90 90)⟩,⟨⟨Z987,Z7236,Z987,Z987⟩,(R u44 Z2138 44),Z3451,(R Z5429 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6180 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1301,(R (R Z7546 u88 88) u104 104),Z1301,Z1301⟩,(R u113 Z2529 113),Z3880⟩,⟨⟨Z503,(R (R Z6955 u70 70) u88 88),Z503,Z503⟩,Z1497,Z2860,(R Z4929 u76 76)⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z7126,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,(R u100 Z1848 100),(R u63 Z3125 63),Z5211⟩,⟨⟨(R Z1070 u86 86),(R Z7277 u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2181,Z3572,Z5490⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6752,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,(R Z7645 u104 104),Z1369,Z1369⟩,(R u113 Z2575 113),Z4186⟩,⟨⟨(R u44 Z585 44),(R Z6999 u70 70),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u22 Z1515 22),(R u113 Z2946 113),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨Z906,(R Z7181 u104 104),Z906,Z906⟩,(R u38 Z1931 38),Z3208,Z5256⟩,⟨⟨(R u22 Z1089 22),Z7341,(R u22 Z1089 22),(R u22 Z1089 22)⟩,Z2319,Z3620,(R Z5530 u90 90)⟩⟩,⟨⟨⟨(R u38 (R u22 Z267 22) 38),(R Z6901 u70 70),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1401,(R Z7750 u104 104),Z1401,Z1401⟩,(R u113 Z2727 113),Z4350⟩,⟨⟨Z693,Z7040,Z693,Z693⟩,(R u63 (R u15 Z1573 15) 63),Z2997,(R Z5044 u76 76)⟩,⟨⟨Z967,(R Z7211 u88 88),Z967,Z967⟩,(R Z2027 u104 104),(R (R u127 Z3263 127) u128 128),Z5299⟩,⟨⟨(R Z1179 u88 88),(R Z7427 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2364,Z3733,Z5660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1277,(R Z7514 u88 88),Z1277,Z1277⟩,(R u127 (R u79 Z2447 79) 127),Z3842⟩,⟨⟨(R u65 Z441 65),(R Z6935 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1444 u76 76) u90 90),(R (R Z2805 u86 86) u102 102),Z4712⟩,⟨⟨(R u79 Z748 79),Z7096,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 (R u65 Z1701 65) 113),Z3071,(R Z5114 u90 90)⟩,⟨⟨Z998,(R Z7241 u104 104),Z998,Z998⟩,(R u44 Z2149 44),Z3456,Z5450⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6527,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z7551 u88 88) u104 104),Z1307,Z1307⟩,(R u113 Z2538 113),(R Z4056 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6969 u70 70),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u22 Z1502 22),Z2880,(R Z4934 u76 76)⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R (R Z7155 u104 104) u116 116),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R u63 Z3140 63),Z5220⟩,⟨⟨(R u22 Z1077 22),Z7292,(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R Z2240 u108 108),Z3579,Z5497⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6761 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R Z7671 u104 104),Z1388,Z1388⟩,(R u49 Z2598 49),Z4238⟩,⟨⟨(R u15 Z621 15),(R (R Z7018 u70 70) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u22 Z1520 22),Z2965,(R Z5004 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z7188 u88 88),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u38 Z1937 38),Z3223,Z5264⟩,⟨⟨(R u22 Z1093 22),(R Z7359 u116 116),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2342,Z3639,(R Z5564 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z6906 u70 70),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1405,(R Z7799 u104 104),Z1405,Z1405⟩,(R u113 Z2738 113),Z4364⟩,⟨⟨Z703,Z7047,Z703,Z703⟩,(R u127 (R u79 Z1599 79) 127),Z3008,Z5062⟩,⟨⟨Z972,Z7215,Z972,Z972⟩,Z2038,(R u63 Z3268 63),Z5304⟩,⟨⟨(R u22 Z1186 22),Z7451,(R u22 Z1186 22),(R u22 Z1186 22)⟩,Z2375,Z3758,Z5728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1287,(R Z7527 u88 88),Z1287,Z1287⟩,(R (R Z2503 u108 108) u128 128),Z3861⟩,⟨⟨Z459,(R (R Z6943 u70 70) u116 116),Z459,Z459⟩,Z1469,(R u127 Z2840 127),(R Z4904 u76 76)⟩,⟨⟨(R u79 Z755 79),Z7106,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z1736 u36 36),(R u44 Z3087 44),Z5145⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R Z7250 u104 104),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,Z2156,Z3498,Z5460⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6720 u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,Z7586,Z1311,Z1311⟩,(R u49 Z2543 49),(R Z4112 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z6983 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1506,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R Z4958 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7171 u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1897,(R u127 Z3154 127),(R Z5232 u90 90)⟩,⟨⟨(R u22 Z1081 22),(R Z7309 u88 88),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u44 Z2248 44),Z3595,Z5504⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z6804 u88 88),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1393,Z7695,Z1393,Z1393⟩,(R u113 Z2635 113),Z4248⟩,⟨⟨(R u79 Z647 79),(R Z7025 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1542,Z2981,(R Z5009 u76 76)⟩,⟨⟨Z926,(R Z7199 u116 116),Z926,Z926⟩,(R u38 Z1942 38),(R u63 Z3232 63),Z5288⟩,⟨⟨Z1130,(R Z7395 u116 116),Z1130,Z1130⟩,(R u38 Z2350 38),Z3647,(R Z5581 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z6910 u70 70) u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1409,(R Z7829 u104 104),Z1409,Z1409⟩,Z2753,(R Z4413 u90 90)⟩,⟨⟨(R u15 Z726 15),Z7052,(R u15 Z726 15),(R u15 Z726 15)⟩,Z1630,(R u63 Z3024 63),(R Z5088 u90 90)⟩,⟨⟨Z977,Z7223,Z977,Z977⟩,Z2110,Z3317,Z5310⟩,⟨⟨(R u22 Z1193 22),(R Z7472 u104 104),(R u22 Z1193 22),(R u22 Z1193 22)⟩,Z2384,Z3763,Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1295,(R (R Z7539 u88 88) u104 104),Z1295,Z1295⟩,(R u113 Z2525 113),Z3875⟩,⟨⟨Z475,(R (R Z6948 u70 70) u88 88),Z475,Z475⟩,Z1481,(R u127 Z2850 127),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨(R u15 Z762 15),Z7117,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z1789 u36 36),(R (R Z3119 u116 116) u128 128),Z5187⟩,⟨⟨Z1023,Z7264,Z1023,Z1023⟩,Z2170,Z3560,Z5484⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,(R Z7631 u116 116),Z1355,Z1355⟩,(R u49 Z2551 49),(R Z4134 u90 90)⟩,⟨⟨(R u79 Z551 79),(R Z6990 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u22 Z1511 22),(R u49 Z2921 49),(R Z4965 u76 76)⟩,⟨⟨Z864,Z7175,Z864,Z864⟩,(R u38 Z1925 38),Z3199,Z5245⟩,⟨⟨(R u22 Z1085 22),(R Z7319 u88 88),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u44 Z2255 44),Z3615,Z5508⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6866 u104 104) u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,(R Z7730 u116 116),Z1397,Z1397⟩,(R Z2668 u36 36),Z4322⟩,⟨⟨(R u79 Z659 79),(R Z7036 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1552 u86 86) u90 90),Z2989,(R Z5032 u76 76)⟩,⟨⟨Z951,(R Z7203 u88 88),Z951,Z951⟩,(R u38 Z1950 38),(R u127 Z3254 127),Z5292⟩,⟨⟨Z1168,(R (R Z7408 u88 88) u116 116),Z1168,Z1168⟩,Z2358,Z3675,(R Z5586 u90 90)⟩⟩,⟨⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),(R Z6917 u70 70),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104)⟩,Z1413,(R u38 (R u22 Z2769 22) 38),(R Z4418 u90 90)⟩,⟨⟨(R u15 Z737 15),Z7069,(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z1655 u128 128),(R u127 Z3049 127),Z5097⟩,⟨⟨Z982,Z7228,Z982,Z982⟩,Z2121,Z3351,(R Z5423 u90 90)⟩,⟨⟨Z1235,(R Z7501 u88 88),Z1235,Z1235⟩,Z2393,Z3773,Z5741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5748,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,(R (R Z7509 u88 88) u116 116),Z1260,Z1260⟩,(R u127 (R u79 Z2437 79) 127),Z3823⟩,⟨⟨(R u65 Z434 65),(R Z6930 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1438,(R (R Z2802 u86 86) u102 102),Z4550⟩,⟨⟨(R u79 Z745 79),Z7081,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3062 127),(R Z5104 u90 90)⟩,⟨⟨Z988,Z7238,Z988,Z988⟩,(R u44 Z2139 44),Z3452,Z5439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6192,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R (R Z7548 u88 88) u104 104),Z1304,Z1304⟩,(R u113 Z2530 113),Z3881⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z6956 u70 70) u88 88) u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1499,Z2872,(R Z4930 u76 76)⟩,⟨⟨(R u79 Z787 79),Z7127,(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R u63 Z3126 63),Z5214⟩,⟨⟨(R Z1071 u86 86),Z7289,(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2189,Z3574,Z5491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6754,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1375,(R Z7649 u116 116),Z1375,Z1375⟩,(R u113 Z2576 113),Z4194⟩,⟨⟨Z618,(R (R Z7009 u70 70) u104 104),Z618,Z618⟩,(R u22 Z1517 22),(R u113 Z2947 113),(R Z4980 u76 76)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z7184,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R u38 Z1934 38),Z3212,Z5260⟩,⟨⟨(R u22 Z1090 22),Z7342,(R u22 Z1090 22),(R u22 Z1090 22)⟩,Z2321,Z3632,(R Z5538 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6902 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1402,(R (R Z7751 u104 104) u116 116),Z1402,Z1402⟩,(R u113 Z2731 113),Z4354⟩,⟨⟨Z695,Z7042,Z695,Z695⟩,(R u127 (R u79 Z1589 79) 127),Z3002,(R Z5051 u76 76)⟩,⟨⟨Z969,(R (R Z7212 u88 88) u116 116),Z969,Z969⟩,(R Z2028 u104 104),(R u63 Z3265 63),Z5300⟩,⟨⟨(R Z1180 u88 88),Z7432,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u38 Z2365 38),Z3735,Z5662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1283 u90 90),(R (R Z7515 u88 88) u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2454,Z3847⟩,⟨⟨(R u65 Z449 65),(R Z6936 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1445 u76 76),Z2806,Z4718⟩,⟨⟨(R u79 Z750 79),Z7097,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u113 (R u65 Z1704 65) 113),Z3082,Z5127⟩,⟨⟨Z999,(R Z7245 u116 116),Z999,Z999⟩,(R u44 Z2150 44),Z3458,Z5451⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6713 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1308,(R (R Z7564 u88 88) u116 116),Z1308,Z1308⟩,(R u113 Z2540 113),(R Z4062 u76 76)⟩,⟨⟨(R Z510 u90 90),(R Z6971 u70 70),(R Z510 u90 90),(R Z510 u90 90)⟩,Z1503,Z2883,(R Z4935 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z7156 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u38 Z1873 38),(R u127 Z3151 127),Z5221⟩,⟨⟨(R u22 Z1078 22),(R Z7293 u88 88),(R u22 Z1078 22),(R u22 Z1078 22)⟩,Z2241,Z3589,Z5499⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R Z7685 u116 116),Z1389,Z1389⟩,(R u113 Z2632 113),Z4240⟩,⟨⟨(R u15 Z622 15),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1529,Z2971,(R Z5005 u76 76)⟩,⟨⟨Z917,Z7190,Z917,Z917⟩,(R u38 Z1939 38),(R Z3224 u128 128),Z5265⟩,⟨⟨(R u22 Z1095 22),(R (R Z7380 u104 104) u116 116),(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2344,Z3641,(R Z5570 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z6907 u70 70),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1406,(R Z7801 u104 104),Z1406,Z1406⟩,(R u113 Z2739 113),Z4366⟩,⟨⟨Z716,Z7049,Z716,Z716⟩,Z1617,(R Z3013 u90 90),Z5069⟩,⟨⟨Z973,Z7216,Z973,Z973⟩,(R u38 Z2044 38),(R u63 Z3271 63),Z5307⟩,⟨⟨Z1187,Z7452,Z1187,Z1187⟩,Z2377,Z3759,Z5729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,(R (R Z7528 u88 88) u116 116),Z1292,Z1292⟩,(R (R Z2504 u104 104) u128 128),Z3866⟩,⟨⟨Z460,(R Z6944 u70 70),Z460,Z460⟩,Z1470,(R u127 Z2841 127),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z757 79),Z7108,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u100 Z1752 100),(R u44 Z3091 44),Z5146⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z7254 u116 116),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,Z2167,Z3510,Z5461⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6729 u70 70),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1314,Z7587,Z1314,Z1314⟩,(R u49 Z2544 49),(R Z4118 u76 76)⟩,⟨⟨(R u15 Z524 15),(R Z6984 u70 70),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1507,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R Z4962 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7172,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z1918 u102 102),(R u127 Z3166 127),(R Z5233 u90 90)⟩,⟨⟨(R u22 Z1082 22),(R Z7310 u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u44 Z2249 44),Z3596,Z5505⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z6817,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1394,(R (R Z7715 u104 104) u116 116),Z1394,Z1394⟩,(R u113 Z2636 113),Z4250⟩,⟨⟨(R u79 Z648 79),(R Z7032 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1547 u86 86) u90 90),Z2982,(R Z5010 u76 76)⟩,⟨⟨Z939,Z7200,Z939,Z939⟩,(R u38 Z1943 38),(R u63 Z3238 63),Z5289⟩,⟨⟨Z1141,(R Z7399 u88 88),Z1141,Z1141⟩,Z2351,Z3651,(R Z5582 u90 90)⟩⟩,⟨⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R Z6913 u70 70),(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨Z1410,(R (R Z7830 u104 104) u116 116),Z1410,Z1410⟩,Z2755,(R Z4414 u90 90)⟩,⟨⟨(R u15 Z727 15),(R Z7054 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z1644,(R u63 Z3025 63),Z5091⟩,⟨⟨Z979,(R Z7224 u116 116),Z979,Z979⟩,Z2112,Z3318,Z5311⟩,⟨⟨(R u22 Z1195 22),(R Z7473 u104 104),(R u22 Z1195 22),(R u22 Z1195 22)⟩,Z2386,Z3764,Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R Z7542 u88 88),Z1296,Z1296⟩,(R u113 Z2526 113),Z3876⟩,⟨⟨Z481,(R (R Z6949 u70 70) u88 88),Z481,Z481⟩,Z1494,(R u127 Z2852 127),(R Z4924 u76 76)⟩,⟨⟨(R u15 Z764 15),Z7118,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u100 Z1796 100),(R (R Z3120 u108 108) u128 128),Z5190⟩,⟨⟨(R u22 Z1025 22),Z7270,(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2172,Z3563,Z5485⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6748,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1363,(R Z7636 u104 104),Z1363,Z1363⟩,(R u113 Z2572 113),Z4138⟩,⟨⟨(R u79 Z555 79),(R Z6993 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1512,(R u49 Z2932 49),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R u22 Z875 22),Z7176,(R u22 Z875 22),(R u22 Z875 22)⟩,(R u38 Z1927 38),Z3200,Z5247⟩,⟨⟨(R u22 Z1086 22),Z7332,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u44 Z2258 44),Z3616,(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6867 u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1398,Z7732,Z1398,Z1398⟩,(R Z2670 u36 36),Z4326⟩,⟨⟨(R u79 Z660 79),Z7037,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u63 (R u15 Z1563 15) 63),Z2990,(R Z5033 u76 76)⟩,⟨⟨Z960,(R Z7204 u88 88),Z960,Z960⟩,Z1978,(R u127 Z3257 127),Z5294⟩,⟨⟨Z1171,(R Z7409 u88 88),Z1171,Z1171⟩,(R u38 Z2359 38),Z3680,Z5606⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R (R Z6918 u70 70) u88 88),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,Z1414,(R u38 (R u22 Z2773 22) 38),Z4466⟩,⟨⟨(R u15 Z741 15),Z7074,(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z1656 u88 88) u128 128),(R u127 Z3050 127),Z5098⟩,⟨⟨Z983,(R Z7231 u104 104),Z983,Z983⟩,Z2125,Z3357,(R Z5424 u90 90)⟩,⟨⟨Z1236,(R Z7502 u88 88),Z1236,Z1236⟩,(R u63 (R u15 Z2411 15) 63),Z3793,Z5743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14684 ok14684)
