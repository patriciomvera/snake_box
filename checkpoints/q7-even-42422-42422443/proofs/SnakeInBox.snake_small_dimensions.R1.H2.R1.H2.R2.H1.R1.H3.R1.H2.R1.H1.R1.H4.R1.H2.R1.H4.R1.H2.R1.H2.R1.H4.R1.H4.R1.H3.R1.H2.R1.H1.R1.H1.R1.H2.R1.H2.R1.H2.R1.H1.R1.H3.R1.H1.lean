import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21010 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15839256684) (lf 155653) (lf 155653)) (node (lf 32438747488267) (lf 8707800054874742849596) (lf 32438747488267) (lf 32438747488267)) (lf 121510733373595) (lf 3211529)) (node (node (lf 1946296333) (lf 129751768203276) (lf 1946296333) (lf 1946296333)) (lf 138001394393259) (lf 1990891) (lf 3375473)) (node (node (lf 85771907383428) (lf 8560181044298291658772) (lf 85771907383428) (lf 85771907383428)) (lf 6107553867) (lf 7584211023) (lf 9298140883638609985564)) (node (node (lf 1564833) (lf 114362497499206) (lf 1564833) (lf 1564833)) (lf 12470512451469814947858) (lf 8389615707) (lf 123157516910646))) (node (node (node (lf 106501) (lf 8117233999950018412552) (lf 106501) (lf 106501)) (node (lf 15839232170) (lf 8707854102468317904964) (lf 15839232170) (lf 15839232170)) (lf 8389402717) (lf 3260709)) (node (node (lf 11745222795) (lf 8560181039900245147660) (lf 11745222795) (lf 11745222795)) (lf 139101174472891) (lf 7047274567) (lf 3539325)) (node (node (lf 466953) (lf 107763280150566) (lf 466953) (lf 466953)) (lf 6241787973) (lf 13577380161132323242064) (lf 131952670539816)) (node (node (lf 794657) (lf 13959594064) (lf 794657) (lf 794657)) (lf 1089990970819895442) (lf 114852675792889672121417788) (lf 117661569302606))) (node (node (node (lf 13355786375) (lf 129751499767816) (lf 13355786375) (lf 13355786375)) (node (lf 133602945163411) (lf 990907374527807570) (lf 133602945163411) (lf 133602945163411)) (lf 139103053717661) (lf 3547567)) (node (node (lf 114908697059469) (lf 91269397528596) (lf 114908697059469) (lf 114908697059469)) (lf 11806208975238779568160) (lf 1621357445551800360) (lf 131951059927056)) (node (node (lf 1286173) (lf 11409457194) (lf 1286173) (lf 1286173)) (lf 131405666967751) (lf 7718199347) (lf 7822347324439237607470)) (node (node (lf 1368103) (lf 8117477217419641045042) (lf 1368103) (lf 1368103)) (lf 7852433429) (lf 2105591) (lf 8265123246295321624660))) (node (node (node (lf 1138699) (lf 7674512144379207122956) (lf 1138699) (lf 1138699)) (lf 9076653869361651826838) (lf 106390194929471084095471648) (lf 3178841)) (node (node (lf 82814444134824463330082835) (lf 7453286327881157722132) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 14228693124) (lf 16040943787) (lf 138548935098396)) (node (node (lf 103914386137229) (lf 127555697705016) (lf 103914386137229) (lf 103914386137229)) (lf 6510223377) (lf 2023639) (lf 1736788)) (node (node (lf 2751782921) (lf 7674755362948341383224) (lf 2751782921) (lf 2751782921)) (lf 135804116066455) (lf 8657969217) (lf 801722103908155412)))) (node (node (node (node (lf 1138821) (lf 1062960575552520266) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 7674755369545411149892) (lf 12550791339) (lf 12550791339)) (lf 8191345281055680184474) (lf 3490065)) (node (node (lf 86321394720901) (lf 8707691942095406694412) (lf 86321394720901) (lf 86321394720901)) (lf 138001260109979) (lf 7852597349) (lf 3539313)) (node (node (lf 116558702747780) (lf 8707773011286746021908) (lf 116558702747780) (lf 116558702747780)) (lf 128656686538890) (lf 16175194343) (lf 123156577386536)) (node (node (lf 1826971) (lf 129755660517446) (lf 1826971) (lf 1826971)) (lf 133605092925651) (lf 16980599019) (lf 113262583201856))) (node (node (node (lf 10000343173) (lf 7674593206973476683784) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 8560235114981610897478) (lf 1433647) (lf 1433647)) (lf 6241820701) (lf 3359023)) (node (node (lf 13892968591) (lf 909804098328018956) (lf 13892968591) (lf 13892968591)) (lf 16980123837) (lf 16577798375) (lf 92368640737296)) (node (node (lf 3959644179) (lf 127554489745446) (lf 3959644179) (lf 3959644179)) (lf 6241787917) (lf 132507192074449) (lf 8855446054063609479208)) (node (node (lf 10805813393) (lf 14093811794) (lf 10805813393) (lf 10805813393)) (lf 5704933445) (lf 141304224653533) (lf 123159530176596))) (node (node (node (lf 13355901063) (lf 7748434226463977652232) (lf 13355901063) (lf 13355901063)) (lf 133053122240658) (lf 1135030266232520860) (lf 3293509)) (node (node (lf 114909770817677) (lf 101165002326036) (lf 114909770817677) (lf 114909770817677)) (lf 11806492703664705568800) (lf 16175145189) (lf 7822176177757792567324)) (node (node (lf 86322065875085) (lf 115460666966066) (lf 86322065875085) (lf 86322065875085)) (lf 8191291231262545068174) (lf 16846315699) (lf 116560447045686)) (node (node (lf 100617059377319) (lf 936846586813218866) (lf 100617059377319) (lf 100617059377319)) (lf 64327135043605) (lf 2056431) (lf 860290892048072712))) (node (node (node (lf 9597722763) (lf 666609718449569804) (lf 9597722763) (lf 9597722763)) (lf 3825655849) (lf 1013431976714698912) (lf 3490139)) (node (node (lf 14161191059) (lf 801722105317441556) (lf 14161191059) (lf 14161191059)) (lf 56630687883271) (lf 9224444023324234301610) (lf 113260167282716)) (node (node (lf 6936696433977169445004) (lf 111063291478076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 123709085573265) (lf 16577781975) (lf 1966192)) (node (node (lf 3825541129) (lf 936849885348102200) (lf 3825541129) (lf 3825541129)) (lf 1108007568553853078) (lf 17249050849) (lf 12819152934)))) (node (node (node (node (lf 1204363) (lf 115461539659858) (lf 1204363) (lf 1204363)) (node (lf 15772115115) (lf 909834884653596740) (lf 15772115115) (lf 15772115115)) (lf 1810525) (lf 3293461)) (node (node (lf 702640716170477700) (lf 8707709956493916209164) (lf 702640716170477700) (lf 702640716170477700)) (lf 9224227824150619963546) (lf 893029) (lf 3309941)) (node (node (lf 14429642899) (lf 936830094138802196) (lf 14429642899) (lf 14429642899)) (lf 7315529803) (lf 16040943791) (lf 105564391079976)) (node (node (lf 8191210140627507527822) (lf 120959835799626) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 133604958691475) (lf 16846315707) (lf 131954281152576))) (node (node (node (lf 13221666949) (lf 103363220307976) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 8707800062571324244042) (lf 131403384971431) (lf 131403384971431)) (lf 139103322218715) (lf 3506491)) (node (node (lf 44531361882121) (lf 936825696092291084) (lf 44531361882121) (lf 44531361882121)) (lf 516155) (lf 16040911015) (lf 1179664)) (node (node (lf 12550643867) (lf 8560226090190170095654) (lf 12550643867) (lf 12550643867)) (lf 7315431437) (lf 1153054011731837160) (lf 116559910174766)) (node (node (lf 15100813457) (lf 129757942218856) (lf 15100813457) (lf 15100813457)) (lf 64327135158341) (lf 1153060609606910172) (lf 131955757547606))) (node (node (node (lf 9740061023700435124228) (lf 8117414143935113560072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 93696104730989123407757334) (lf 778331) (lf 3260743)) (node (node (lf 936828446616682632) (lf 111060607123476) (lf 936828446616682632) (lf 936828446616682632)) (lf 1153027620231151800) (lf 1925227) (lf 102265050841116)) (node (node (lf 121506572230797) (lf 11946328114) (lf 121506572230797) (lf 121506572230797)) (lf 1712209) (lf 1675407238955417700) (lf 138550948364346)) (node (node (lf 100617059360903) (lf 8560280139982768406578) (lf 100617059360903) (lf 100617059360903)) (lf 121510330671253) (lf 1958111) (lf 860285394758287372))) (node (node (node (lf 11476787339) (lf 103363488743436) (lf 11476787339) (lf 11476787339)) (lf 12416639145) (lf 942181) (lf 3490145)) (node (node (lf 14161240211) (lf 828743703081713684) (lf 14161240211) (lf 14161240211)) (lf 1468229559387742214) (lf 8389533805) (lf 131951865233436)) (node (node (lf 8117414155484147122316) (lf 12617416764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 123159329751184) (lf 17248886969) (lf 131955623329876)) (node (node (lf 128105521160359) (lf 8117450201319434911804) (lf 128105521160359) (lf 128105521160359)) (lf 189122443133012) (lf 2105537) (lf 12819300408)))) (node (node (node (node (lf 1409359877) (lf 7453115184498247565320) (lf 1409359877) (lf 1409359877)) (node (lf 15906349227) (lf 8117513256112264724548) (lf 15906349227) (lf 15906349227)) (lf 8389369947) (lf 3522845)) (node (node (lf 9731956875) (lf 8117450174931155845132) (lf 9731956875) (lf 9731956875)) (lf 68723839311931) (lf 15906709733) (lf 3219847)) (node (node (lf 963870385950048390) (lf 1062930883705405460) (lf 963870385950048390) (lf 963870385950048390)) (lf 5033730061) (lf 8855513644349823500462) (lf 116559507521576)) (node (node (lf 4362346525) (lf 115462680232016) (lf 4362346525) (lf 4362346525)) (lf 133605361344659) (lf 9298289549712696230074) (lf 8043735284817523802176))) (node (node (node (lf 4765048839) (lf 114358336749576) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 8560235120479169036368) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139103053766813) (lf 3440961)) (node (node (lf 10035389081661512728588) (lf 8707854071681992327180) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1564859) (lf 1908841) (lf 8265006115321614434320)) (node (node (lf 12550627467) (lf 114360618450986) (lf 12550627467) (lf 12550627467)) (lf 100949364644900102929465358) (lf 1153054011597586640) (lf 7822284274044454305838)) (node (node (lf 19596607528) (lf 8117459203021131530290) (lf 19596607528) (lf 19596607528)) (lf 7852499029) (lf 1153060608667254972) (lf 131956428636256))) (node (node (node (lf 756683911430455428) (lf 1044909888126124040) (lf 756683911430455428) (lf 756683911430455428)) (lf 100617327796375) (lf 1827031) (lf 3490127)) (node (node (lf 1204243) (lf 127553281785876) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 16846266603) (lf 116558702215196)) (node (node (lf 121506840682645) (lf 111063023042616) (lf 121506840682645) (lf 121506840682645)) (lf 62128917192783) (lf 1675407238955302996) (lf 123158187999296)) (node (node (lf 1035927981128999046) (lf 7674728341350577111096) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 120960574849172) (lf 8658067569) (lf 860280997248581652))) (node (node (node (lf 13624500363) (lf 114358605185036) (lf 13624500363) (lf 13624500363)) (lf 94905178124558541550600218) (lf 1925349) (lf 3342691)) (node (node (lf 5704491029) (lf 7674728321559367811092) (lf 5704491029) (lf 5704491029)) (lf 126457663250566) (lf 16980517101) (lf 8265096193911231774748)) (node (node (lf 86441664369572614215221262) (lf 120959433146436) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 131956429430928) (lf 16510681272) (lf 131956428636256)) (node (node (lf 127555698237606) (lf 7674755365147364638780) (lf 127555698237606) (lf 127555698237606)) (lf 121510733439179) (lf 3162371) (lf 13960208464))))) (node (node (node (node (node (lf 155655) (lf 1564788) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 8560280145480326545468) (lf 58827831894059) (lf 58827831894059)) (lf 138003542139035) (lf 3293449)) (node (node (lf 86321394720907) (lf 9396191244) (lf 86321394720907) (lf 86321394720907)) (lf 138001394393243) (lf 133056612319460) (lf 3457393)) (node (node (lf 116558702747794) (lf 8707754996888236507156) (lf 116558702747794) (lf 116558702747794)) (lf 129206509461643) (lf 7584210991) (lf 9298167905236374257692)) (node (node (lf 1269911) (lf 115462009143366) (lf 1269911) (lf 1269911)) (lf 12470512453668838203410) (lf 8389615675) (lf 7822284280641524072506))) (node (node (node (lf 172037) (lf 666607519426314248) (lf 172037) (lf 172037)) (node (lf 15839084684) (lf 990899677946413124) (lf 15839084684) (lf 15839084684)) (lf 6510321693) (lf 3309861)) (node (node (lf 13892706443) (lf 7674755338759085572108) (lf 13892706443) (lf 13892706443)) (lf 12685107357) (lf 7047274535) (lf 3383707)) (node (node (lf 1269787) (lf 108862791794726) (lf 1269787) (lf 1269787)) (lf 7315529797) (lf 13577380161132323209296) (lf 138549740404776)) (node (node (lf 4362346513) (lf 120960372670546) (lf 4362346513) (lf 4362346513)) (lf 1089990970954113170) (lf 139105067180253) (lf 123159127523406))) (node (node (node (lf 11208351879) (lf 9127755784) (lf 11208351879) (lf 11208351879)) (node (lf 133603213598867) (lf 1062964968565866578) (lf 133603213598867) (lf 133603213598867)) (lf 1135030266232520916) (lf 3178821)) (node (node (lf 114908697059465) (lf 93468420816916) (lf 114908697059465) (lf 114908697059465)) (lf 11806492703664705601592) (lf 1621357445551783976) (lf 138548129792016)) (node (node (lf 51129237020685) (lf 101167015591986) (lf 51129237020685) (lf 51129237020685)) (lf 114912858267791) (lf 16577880275) (lf 102266795671606)) (node (node (lf 30239724216359) (lf 909824989048946738) (lf 30239724216359) (lf 30239724216359)) (lf 64327672045637) (lf 2105583) (lf 9298167936022699835476))) (node (node (node (lf 2885787659) (lf 8117234002149041668108) (lf 2885787659) (lf 2885787659)) (lf 9076653868811560468630) (lf 141302345474257) (lf 3277145)) (node (node (lf 10134659219) (lf 7674647256766074994708) (lf 10134659219) (lf 10134659219)) (lf 15302434948) (lf 16846250187) (lf 7822284264148849655836)) (node (node (lf 121506572181645) (lf 129754720993336) (lf 121506572181645) (lf 121506572181645)) (lf 7583965201) (lf 2023607) (lf 1753174)) (node (node (lf 7046766631) (lf 8707773031077955321912) (lf 7046766631) (lf 7046766631)) (lf 1108007568553951430) (lf 8657838145) (lf 909832138022010900)))) (node (node (node (node (lf 1204357) (lf 945870283775557712) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7748542345840383574084) (lf 11745452171) (lf 11745452171)) (lf 9224371956933029675162) (lf 3522833)) (node (node (lf 9731940485) (lf 7231970430594467725324) (lf 9731940485) (lf 9731940485)) (lf 138001260044443) (lf 7047258181) (lf 3178869)) (node (node (lf 5838659603) (lf 909808496374530068) (lf 5838659603) (lf 5838659603)) (lf 128657491845258) (lf 16175194319) (lf 100066832859176)) (node (node (lf 1237135) (lf 13288505414) (lf 1237135) (lf 1237135)) (lf 118211795902611) (lf 16980599003) (lf 116561118134336))) (node (node (node (lf 13221568645) (lf 8560036922513145774088) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 8560280150977884684358) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 68725718556701) (lf 3162419)) (node (node (lf 1187857) (lf 8117504218126684389388) (lf 1187857) (lf 1187857)) (lf 16980091037) (lf 15638257863) (lf 7822176171160722800656)) (node (node (lf 6107389979) (lf 129753513033766) (lf 6107389979) (lf 6107389979)) (lf 7315529741) (lf 141303419347177) (lf 102266258800686)) (node (node (lf 12953329821) (lf 127558113624156) (lf 12953329821) (lf 12953329821)) (lf 7852433491) (lf 141304224653501) (lf 131955623329876))) (node (node (node (lf 13356032135) (lf 8117369107938839773192) (lf 13356032135) (lf 13356032135)) (lf 133053390676114) (lf 1135028616763703452) (lf 3342661)) (node (node (lf 114909770817673) (lf 103364025614356) (lf 114909770817673) (lf 114909770817673)) (lf 106115557171361) (lf 15638241449) (lf 95667980976156)) (node (node (lf 103914386186389) (lf 120958225186866) (lf 103914386186389) (lf 103914386186389)) (lf 8781650092566125297806) (lf 16309182643) (lf 123157516910646)) (node (node (lf 96218610196615) (lf 8117513246216660074546) (lf 96218610196615) (lf 96218610196615)) (lf 121510330785989) (lf 2056383) (lf 860268902083624972))) (node (node (node (lf 10403029131) (lf 91268860657676) (lf 10403029131) (lf 10403029131)) (lf 4362543145) (lf 1153045214564941984) (lf 3318163)) (node (node (lf 12013723795) (lf 7231952420594004721684) (lf 12013723795) (lf 12013723795)) (lf 1468229559387799623) (lf 1941613) (lf 116558702215196)) (node (node (lf 8117288054694580748428) (lf 114361826410556) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 132505178595473) (lf 16577781943) (lf 2064508)) (node (node (lf 7046897705) (lf 945857084602859576) (lf 7046897705) (lf 7046897705)) (lf 712789) (lf 17249050817) (lf 860285396771553322)))) (node (node (node (node (lf 80273610948740) (lf 127556167565416) (lf 80273610948740) (lf 80273610948740)) (node (lf 15771984011) (lf 8117504248913009967172) (lf 15771984011) (lf 15771984011)) (lf 6510321755) (lf 3375389)) (node (node (lf 3154255887) (lf 7453367388276404027404) (lf 3154255887) (lf 3154255887)) (lf 9224227823600260169882) (lf 7852564549) (lf 3342709)) (node (node (lf 12282159239) (lf 8117513229723985657876) (lf 12282159239) (lf 12282159239)) (lf 5436432397) (lf 16040911055) (lf 7822284270745919422504)) (node (node (lf 1318945) (lf 127556905664586) (lf 1318945) (lf 1318945)) (lf 133605361377491) (lf 16846250203) (lf 138551351017536))) (node (node (node (lf 882786900221427845) (lf 107761266884616) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 855780147877691534) (lf 945866980207509578) (lf 855780147877691534) (lf 855780147877691534)) (lf 123709890977949) (lf 3350935)) (node (node (lf 10035172900632860393480) (lf 8560235083095773691916) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 516151) (lf 16577781959) (lf 116557896908816)) (node (node (lf 14698127515) (lf 945847188998209574) (lf 14698127515) (lf 14698127515)) (lf 7315628045) (lf 1085498367919587536) (lf 123156980039726)) (node (node (lf 15101075617) (lf 15570206824) (lf 15101075617) (lf 15101075617)) (lf 46734814781461) (lf 1153060609606910140) (lf 138552827412566))) (node (node (node (lf 92918464454791) (lf 8560181037701221892104) (lf 92918464454791) (lf 92918464454791)) (lf 101717107957927) (lf 778319) (lf 3342663)) (node (node (lf 936836693155233932) (lf 114359142055956) (lf 936836693155233932) (lf 936836693155233932)) (lf 9445602264933595545760) (lf 7315742763) (lf 105563585773596)) (node (node (lf 121508719730843) (lf 103366441533496) (lf 121508719730843) (lf 121508719730843)) (lf 6510223439) (lf 1675407238955417684) (lf 1572928)) (node (node (lf 819750800968704134) (lf 990889782341763122) (lf 819750800968704134) (lf 819750800968704134)) (lf 120960574963908) (lf 1958079) (lf 882810539720867852))) (node (node (node (lf 13624270987) (lf 107761535320076) (lf 13624270987) (lf 13624270987)) (lf 12953526441) (lf 942183) (lf 3514795)) (node (node (lf 14161436819) (lf 7231970434992514236436) (lf 14161436819) (lf 14161436819)) (lf 118211393151111) (lf 16175177963) (lf 138548935098396)) (node (node (lf 8117414157133615890572) (lf 111063828348996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 131955422773392) (lf 17181884648) (lf 138552693194836)) (node (node (lf 128104447402121) (lf 8707746011679214305340) (lf 128104447402121) (lf 128104447402121)) (lf 1794139) (lf 17248952545) (lf 12819333180)))) (node (node (node (node (lf 73733) (lf 8559919828922833928200) (lf 73733) (lf 73733)) (node (lf 15906201741) (lf 8707809066472044118084) (lf 15906201741) (lf 15906201741)) (lf 6241869853) (lf 3408159)) (node (node (lf 9731956871) (lf 8560172032700990390284) (lf 9731956871) (lf 9731956871)) (lf 68723570860061) (lf 15638241477) (lf 3391869)) (node (node (lf 3825377289) (lf 97867675353126) (lf 3825377289) (lf 3825377289)) (lf 7315628107) (lf 62129722695761) (lf 117659019165736)) (node (node (lf 6509830173) (lf 120960238452816) (lf 6509830173) (lf 6509830173)) (lf 1089990970954121427) (lf 2072701) (lf 8265096213702441074752))) (node (node (node (lf 9597689991) (lf 115457848393736) (lf 9597689991) (lf 9597689991)) (node (lf 63225878470707) (lf 8560280156475442823248) (lf 63225878470707) (lf 63225878470707)) (lf 139103322218709) (lf 3473729)) (node (node (lf 10035389081661512728584) (lf 8707908114877520871436) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 1564855) (lf 1621357445551800420) (lf 113259361976336)) (node (node (lf 14698111115) (lf 115460130095146) (lf 14698111115) (lf 14698111115)) (lf 114912858300615) (lf 1990771) (lf 116559910174766)) (node (node (lf 160535408869380) (lf 891810590539431986) (lf 160535408869380) (lf 160535408869380)) (lf 6241820693) (lf 1056879) (lf 138553498501216))) (node (node (node (lf 92368171745412) (lf 81373255860236) (lf 92368171745412) (lf 92368171745412)) (lf 135801968418983) (lf 1827023) (lf 3162451)) (node (node (lf 3422724115) (lf 129752305074196) (lf 3422724115) (lf 3422724115)) (lf 1459221260487139332) (lf 15906726091) (lf 119857237147676)) (node (node (lf 103914654638221) (lf 114361557975096) (lf 103914654638221) (lf 103914654638221)) (lf 53331750412305) (lf 7986667575) (lf 131954281152576)) (node (node (lf 1035927981531652230) (lf 7748515317645549535288) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1761367) (lf 8658067553) (lf 12819005460))) (node (node (node (lf 7453250302387237781643) (lf 115458116829196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103916399648939) (lf 1990885) (lf 3178857)) (node (node (lf 10182981046450943836164) (lf 7748515297854340235284) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 126458200121478) (lf 16980484325) (lf 8855392004271011168284)) (node (node (lf 1319067) (lf 127556503011396) (lf 1319067) (lf 1319067)) (lf 1728595) (lf 140753999036600) (lf 138553498501216)) (node (node (lf 127554691580040) (lf 8117477222917199183932) (lf 127554691580040) (lf 127554691580040)) (lf 138003542139091) (lf 3187075) (lf 14094426194))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105015977869372) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1342130966160039946) (lf 8707854098070271393852) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 120410684874907) (lf 3375377)) (node (node (lf 9731940491) (lf 7231952416195958210572) (lf 9731940491) (lf 9731940491)) (lf 102816351084699) (lf 1876069) (lf 3482023)) (node (node (lf 116558232961156) (lf 891794097865015316) (lf 116558232961156) (lf 116558232961156)) (lf 128657491869899) (lf 7449731119) (lf 95668786282536)) (node (node (lf 1269903) (lf 120959567364166) (lf 1269903) (lf 1269903)) (lf 12470512453668972421138) (lf 8255135803) (lf 123157785346106))) (node (node (node (lf 565253) (lf 91268592222216) (lf 565253) (lf 565253)) (node (lf 129754989936780) (lf 8707908145663846449220) (lf 129754989936780) (lf 129754989936780)) (lf 68725987057693) (lf 3326245)) (node (node (lf 11745222791) (lf 8117477196528920117260) (lf 11745222791) (lf 11745222791)) (lf 16980091067) (lf 6912794663) (lf 7084252365015470014480)) (node (node (lf 3959660571) (lf 114360350015526) (lf 3959660571) (lf 3959660571)) (lf 5436383245) (lf 13577380161132188991568) (lf 8265096200508301541416)) (node (node (lf 6509830161) (lf 127557442535506) (lf 6509830161) (lf 6509830161)) (lf 1744981) (lf 139105067180221) (lf 138552290541646))) (node (node (node (lf 13355835527) (lf 6789203534629336137736) (lf 13355835527) (lf 13355835527)) (node (lf 102266796662930) (lf 8707908158857985982556) (lf 102266796662930) (lf 102266796662930)) (lf 1008927827197329564) (lf 3195205)) (node (node (lf 88520417976457) (lf 6567806583544469602324) (lf 88520417976457) (lf 88520417976457)) (lf 96718788228421268288241696) (lf 16175145191) (lf 7084306414808068325404)) (node (node (lf 85837127663781805736280084) (lf 107764085456946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 131405532717255) (lf 16577880243) (lf 105565330604086)) (node (node (lf 30239724199943) (lf 7748569357542543196210) (lf 30239724199943) (lf 30239724199943)) (lf 51132995510293) (lf 2105535) (lf 860268901815189512))) (node (node (node (lf 2885902347) (lf 8559955859918876213260) (lf 2885902347) (lf 2885902347)) (lf 1515577) (lf 123709890896033) (lf 3359067)) (node (node (lf 10403094675) (lf 7748434233061047418900) (lf 10403094675) (lf 10403094675)) (lf 125358554259588) (lf 16846250155) (lf 8265006121918684200988)) (node (node (lf 121508719730837) (lf 12348981304) (lf 121508719730837) (lf 121508719730837)) (lf 62128917192721) (lf 16577880279) (lf 1785946)) (node (node (lf 57728185999399) (lf 7748569360841078079544) (lf 57728185999399) (lf 57728185999399)) (lf 999917328870719638) (lf 2105597) (lf 1062954525352886292)))) (node (node (node (node (lf 1138823) (lf 114362028032080) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 8117477227315245695044) (lf 15772016811) (lf 15772016811)) (lf 9224371956933029609626) (lf 3391763)) (node (node (lf 10537279629) (lf 7674692288364302270476) (lf 10537279629) (lf 10537279629)) (lf 9224227824150620029098) (lf 860261) (lf 3195253)) (node (node (lf 5838921751) (lf 8560226080294565445652) (lf 5838921751) (lf 5838921751)) (lf 5436432453) (lf 16175194287) (lf 7084387486198430908456)) (node (node (lf 1564823) (lf 114362765934666) (lf 1564823) (lf 1564823)) (lf 133605361361107) (lf 16980598971) (lf 117660629778496))) (node (node (node (lf 10000375941) (lf 97865662087176) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 1044943972986585158) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8389369885) (lf 3424567)) (node (node (lf 9346855575561) (lf 8560226075896518934540) (lf 9346855575561) (lf 9346855575561)) (lf 1135012671898730652) (lf 15638257831) (lf 8264898028930557345808)) (node (node (lf 10537361555) (lf 11141021734) (lf 10537361555) (lf 10537361555)) (lf 7315628101) (lf 132507057856721) (lf 105564793733166)) (node (node (lf 15100813469) (lf 129757136912476) (lf 15100813469) (lf 15100813469)) (lf 5704933397) (lf 141304224522429) (lf 138552693194836))) (node (node (node (lf 7305658333200028598407) (lf 8117396129536604045320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1089973376620322962) (lf 1135030266232471708) (lf 3162439)) (node (node (lf 720655664502898824) (lf 107762072190996) (lf 720655664502898824) (lf 720655664502898824)) (lf 141300197728441) (lf 16175145129) (lf 7822203199355556839452)) (node (node (lf 121506572230805) (lf 127555295051826) (lf 121506572230805) (lf 121506572230805)) (lf 8781650092566125265038) (lf 1126035163082014898) (lf 1523770)) (node (node (lf 127005338443943) (lf 8560235103986494619698) (lf 127005338443943) (lf 127005338443943)) (lf 121510330785941) (lf 2023663) (lf 860280996711710732))) (node (node (node (lf 11476770955) (lf 97865930522636) (lf 11476770955) (lf 11476770955)) (lf 106115288719529) (lf 1153045214564843680) (lf 3408225)) (node (node (lf 14161207443) (lf 7674674278363839266836) (lf 14161207443) (lf 14161207443)) (lf 1468220762757849094) (lf 68727060930667) (lf 117658213859356)) (node (node (lf 8117414157133615939732) (lf 127555966140476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 132506252353681) (lf 16577650871) (lf 119860995244116)) (node (node (lf 7046766601) (lf 7453367414664683094076) (lf 7046766601) (lf 7046766601)) (lf 794711) (lf 2105585) (lf 105014769909802)))) (node (node (node (node (lf 1089541) (lf 5460866824533992112136) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422538) (lf 8707800059272789360708) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 53332555816989) (lf 3391773)) (node (node (lf 5301739535) (lf 7674728317161321299980) (lf 5301739535) (lf 5301739535)) (lf 1548349) (lf 958565) (lf 3449251)) (node (node (lf 14429642887) (lf 8707854076080038838292) (lf 14429642887) (lf 14429642887)) (lf 6241738821) (lf 16040911023) (lf 9298023796645367906344)) (node (node (lf 270365) (lf 129755928952906) (lf 270365) (lf 270365)) (lf 120410953375891) (lf 16846250171) (lf 7822347334334842257472))) (node (node (node (lf 1105927) (lf 108860778528776) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 8707854105766852788298) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 139103053766869) (lf 3375425)) (node (node (lf 82209907356971112272592904) (lf 945832895347048460) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 516143) (lf 16577781927) (lf 123154966773776)) (node (node (lf 12550627475) (lf 97867943788586) (lf 12550627475) (lf 12550627475)) (lf 1695823) (lf 1153054011731837136) (lf 7822257252446690033710)) (node (node (lf 1008911880453062800) (lf 15838642284) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 64327135158293) (lf 1153060609606779068) (lf 131956025983066))) (node (node (node (lf 92918464454789) (lf 8560226073697495678984) (lf 92918464454789) (lf 92918464454789)) (lf 101717107859607) (lf 1843423) (lf 3359055)) (node (node (lf 936836693155233928) (lf 115458653700116) (lf 936836693155233928) (lf 936836693155233928)) (lf 1153027620231151776) (lf 7181262891) (lf 1277980)) (node (node (lf 88521223348365) (lf 107764488110136) (lf 88521223348365) (lf 88521223348365)) (lf 7583965263) (lf 1675403390463279188) (lf 116561118134336)) (node (node (lf 1035927981531660455) (lf 1044932977870307378) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 120960574963860) (lf 9445859000902036996286) (lf 909832137485139980))) (node (node (node (lf 11476885643) (lf 108861046964236) (lf 11476885643) (lf 11476885643)) (lf 105565532897448) (lf 1594336947366314084) (lf 3162467)) (node (node (lf 7748434236364146507923) (lf 846758101591228436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 126458200178887) (lf 16980484331) (lf 7822347314543632957468)) (node (node (lf 270351) (lf 114362363281476) (lf 270351) (lf 270351)) (lf 1080987069898670224) (lf 140753999036600) (lf 123159932829786)) (node (node (lf 128105521160329) (lf 882808888842813500) (lf 128105521160329) (lf 128105521160329)) (lf 104576584825608357357961242) (lf 17248952513) (lf 13154902084)))) (node (node (node (node (lf 4630585349) (lf 81372987424776) (lf 4630585349) (lf 4630585349)) (node (lf 15906349197) (lf 945863681672626244) (lf 15906349197) (lf 15906349197)) (lf 68725718605853) (lf 3178789)) (node (node (lf 11745239183) (lf 8707745985290935238668) (lf 11745239183) (lf 11745239183)) (lf 68723839311901) (lf 15906676933) (lf 3416479)) (node (node (lf 172041) (lf 101166210285606) (lf 172041) (lf 172041)) (lf 6241738765) (lf 111225898279995991999184976) (lf 119858042454056)) (node (node (lf 270353) (lf 127557308317776) (lf 270353) (lf 270353)) (lf 981902380739747986) (lf 68727329366109) (lf 8265105220901695832128))) (node (node (node (lf 10134560903) (lf 120955406614536) (lf 10134560903) (lf 10134560903)) (node (lf 1378164161762451474) (lf 1044949470544724048) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 123709890928797) (lf 3506497)) (node (node (lf 10035389081661512712200) (lf 1044912087149379596) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1564847) (lf 13282160193960349040680) (lf 116557896908816)) (node (node (lf 14698373275) (lf 127554758180906) (lf 14698373275) (lf 14698373275)) (lf 131405666967755) (lf 7852679251) (lf 123156980039726)) (node (node (lf 160535408869380) (lf 7674755359649806499890) (lf 160535408869380) (lf 160535408869380)) (lf 7852433477) (lf 1007727) (lf 138554572243056))) (node (node (node (lf 92368641532038) (lf 7231790286609372577804) (lf 92368641532038) (lf 92368641532038)) (lf 9076653869361651925158) (lf 1843297) (lf 3195219)) (node (node (lf 5570207763) (lf 9933062164) (lf 5570207763) (lf 5570207763)) (lf 125908377182341) (lf 15906726059) (lf 123155772080156)) (node (node (lf 121506840682637) (lf 115461069619256) (lf 121506840682637) (lf 121506840682637)) (lf 62127843434513) (lf 2023667) (lf 138551351017536)) (node (node (lf 1384489) (lf 8707746009480191049784) (lf 1384489) (lf 1384489)) (lf 5839151175) (lf 8658067521) (lf 801722101760671764))) (node (node (node (lf 1155085) (lf 120955675049996) (lf 1155085) (lf 1155085)) (lf 103916399648923) (lf 1925351) (lf 3211625)) (node (node (lf 117108525670547) (lf 8117450179329202356244) (lf 117108525670547) (lf 117108525670547)) (lf 1035945575865442438) (lf 1135039063399416036) (lf 9298113862040845713436)) (node (node (lf 1319063) (lf 129755526299716) (lf 1319063) (lf 1319063)) (lf 12470512453668972429395) (lf 17181769912) (lf 138554572243056)) (node (node (lf 127555698237576) (lf 8707773033276978577468) (lf 127555698237576) (lf 127555698237576)) (lf 121510733439131) (lf 3219847) (lf 14765514844))))) (node (node (node (node (node (lf 1106053) (lf 107764958265412) (lf 1106053) (lf 1106053)) (node (lf 1342130966965346314) (lf 990895279899902012) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 138003407855771) (lf 3457297)) (node (node (lf 10537246859) (lf 7453313345080875483148) (lf 10537246859) (lf 10537246859)) (lf 138001260109995) (lf 7315726437) (lf 3506545)) (node (node (lf 954848892909928580) (lf 8117477200926966628372) (lf 954848892909928580) (lf 954848892909928580)) (lf 119860593516682) (lf 16175194347) (lf 1376296)) (node (node (lf 1564827) (lf 127556637229126) (lf 1564827) (lf 1564827)) (lf 120410953392339) (lf 16980599027) (lf 8855392020763685584954))) (node (node (node (lf 9463472261) (lf 6789149491433807593480) (lf 9463472261) (lf 9463472261)) (node (lf 15839232140) (lf 1062957271984472132) (lf 15839232140) (lf 15839232140)) (lf 8389369941) (lf 3162411)) (node (node (lf 13892706439) (lf 8707773006888699510796) (lf 13892706439) (lf 13892706439)) (lf 12953559197) (lf 16040927463) (lf 85771570872336)) (node (node (lf 6107144219) (lf 115459861659686) (lf 6107144219) (lf 6107144219)) (lf 7315628113) (lf 132507192107241) (lf 9298113868637915480104)) (node (node (lf 6510092321) (lf 129756465823826) (lf 6510092321) (lf 6510092321)) (lf 6241820755) (lf 139105067049149) (lf 117661971955796))) (node (node (node (lf 11208417415) (lf 7453286321284087955464) (lf 11208417415) (lf 11208417415)) (lf 133053390700723) (lf 9298167940976811344028) (lf 3260741)) (node (node (lf 114908697043081) (lf 97866467393556) (lf 114908697043081) (lf 114908697043081)) (lf 11806492703664705601568) (lf 15638257833) (lf 92369446043676)) (node (node (lf 85837127663781805736280076) (lf 114361155321906) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8781650092566125297862) (lf 16846315731) (lf 1490998)) (node (node (lf 56628540203047) (lf 8117504239017405317170) (lf 56628540203047) (lf 56628540203047)) (lf 64327672045589) (lf 2056439) (lf 12818907144))) (node (node (node (lf 5033517067) (lf 8707529812508821061644) (lf 5033517067) (lf 5033517067)) (lf 4362543159) (lf 1153045214564942032) (lf 3391835)) (node (node (lf 12013707411) (lf 8117369114535909539860) (lf 12013707411) (lf 12013707411)) (lf 125358554259588) (lf 15772246187) (lf 9298023790048298139676)) (node (node (lf 121508719730829) (lf 107764756545596) (lf 121508719730829) (lf 121508719730829)) (lf 132506252353743) (lf 16577880247) (lf 1835104)) (node (node (lf 57727112241161) (lf 8707800052675719594040) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553951382) (lf 17249050865) (lf 105013293514772)))) (node (node (node (node (lf 1204359) (lf 1044950575089516626) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 8707773037675025088580) (lf 12550758539) (lf 12550758539)) (lf 9224371956382669815962) (lf 3277077)) (node (node (lf 10537246853) (lf 8117414146134136815628) (lf 10537246853) (lf 10537246853)) (lf 9224227824150620029082) (lf 7852630117) (lf 3277173)) (node (node (lf 12282159251) (lf 8707800032884510294036) (lf 12282159251) (lf 12282159251)) (lf 6241787979) (lf 16040943823) (lf 102265856147496)) (node (node (lf 1564815) (lf 115462277578826) (lf 1564815) (lf 1564815)) (lf 120410819158163) (lf 16846315739) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 101164197019656) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 8117504252211544850506) (lf 96218744414351) (lf 96218744414351)) (lf 123709890978005) (lf 3359035)) (node (node (lf 18143082815497) (lf 8707800028486463782924) (lf 18143082815497) (lf 18143082815497)) (lf 532543) (lf 16040911047) (lf 8855193839290336739344)) (node (node (lf 10537361547) (lf 8560118003799113007142) (lf 10537361547) (lf 10537361547)) (lf 6241689613) (lf 141303419314385) (lf 1425454)) (node (node (lf 12953329809) (lf 14764900444) (lf 12953329809) (lf 12953329809)) (lf 64327672045651) (lf 139104127525053) (lf 123159664394326))) (node (node (node (lf 2751602697) (lf 8560117987306438590472) (lf 2751602697) (lf 2751602697)) (lf 1499191) (lf 794719) (lf 3211591)) (node (node (lf 7674566190327676371080) (lf 108861583835156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 869299194305118368) (lf 1080992019110461608) (lf 100066027552796)) (node (node (lf 103914386186381) (lf 129754318340146) (lf 103914386186381) (lf 103914386186381)) (lf 8781650092016033906830) (lf 13724936101522781798484) (lf 116560715481146)) (node (node (lf 100616656707719) (lf 945853786067976242) (lf 100616656707719) (lf 100616656707719)) (lf 117112149942421) (lf 2023615) (lf 12818939916))) (node (node (node (lf 13624254603) (lf 101164465455116) (lf 13624254603) (lf 13624254603)) (lf 12953526455) (lf 843877) (lf 3473761)) (node (node (lf 12013756563) (lf 7748461254658811691028) (lf 12013756563) (lf 12013756563)) (lf 1468229558850871302) (lf 8389501035) (lf 123155772080156)) (node (node (lf 8117414157133615939724) (lf 129754989428796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 131956429430990) (lf 16577798329) (lf 123159530176596)) (node (node (lf 101716168335497) (lf 7674728343549600366652) (lf 101716168335497) (lf 101716168335497)) (lf 794709) (lf 2105569) (lf 12819251250)))) (node (node (node (node (lf 872488965) (lf 76974940848136) (lf 872488965) (lf 872488965)) (node (lf 12684976269) (lf 936856482417868868) (lf 12684976269) (lf 12684976269)) (lf 6241869909) (lf 3490077)) (node (node (lf 5301985295) (lf 7748515293456293724172) (lf 5301985295) (lf 5301985295)) (lf 35738222026781) (lf 827461) (lf 3187075)) (node (node (lf 14429905047) (lf 1044916485195890708) (lf 14429905047) (lf 14429905047)) (lf 7315480645) (lf 16040714415) (lf 113260972589096)) (node (node (lf 2214830097) (lf 13556940874) (lf 2214830097) (lf 2214830097)) (lf 133605092909203) (lf 16846119099) (lf 7896161332227578953792))) (node (node (node (lf 4764803079) (lf 111059801817096) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 1062960570519355466) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 121510733455517) (lf 3408193)) (node (node (lf 10035389073414974177288) (lf 8560280119092047478796) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1581247) (lf 15503777959) (lf 105562780467216)) (node (node (lf 14698111123) (lf 108863060230186) (lf 14698111123) (lf 14698111123)) (lf 44535523139655) (lf 1153054011731804368) (lf 105564793733166)) (node (node (lf 19596115972) (lf 7748524321546269409330) (lf 19596115972) (lf 19596115972)) (lf 6241820741) (lf 1139548160517701820) (lf 138553095848026))) (node (node (node (lf 79174032212100) (lf 945830696323792904) (lf 79174032212100) (lf 79174032212100)) (lf 135802102669479) (lf 1827035) (lf 3408207)) (node (node (lf 936836693155217544) (lf 120956211920916) (lf 936836693155217544) (lf 936836693155217544)) (lf 1153027620231119008) (lf 16040960235) (lf 113260167282716)) (node (node (lf 103914654638229) (lf 108863999754296) (lf 103914654638229) (lf 103914654638229)) (lf 5436465169) (lf 13724936101522781798484) (lf 119859653066816)) (node (node (lf 1035923583082487942) (lf 7453367412465659838520) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117112082825364) (lf 2105473) (lf 1062954524816015372))) (node (node (node (lf 13624369291) (lf 111060070252556) (lf 13624369291) (lf 13624369291)) (lf 33539064487979) (lf 1892581) (lf 3195235)) (node (node (lf 1220629) (lf 7453367392674450538516) (lf 1220629) (lf 1220629)) (lf 117661570228358) (lf 16175177957) (lf 8043735265026314502172)) (node (node (lf 221199) (lf 115461874925636) (lf 221199) (lf 221199)) (lf 1080987069898670224) (lf 17181884600) (lf 138553095848026)) (node (node (lf 101166412513416) (lf 8117459208518689669180) (lf 101166412513416) (lf 101166412513416)) (lf 104576584825608357357895706) (lf 17248821441) (lf 13557555274)))) (node (node (node (node (lf 1409392645) (lf 6567707497755597504520) (lf 1409392645) (lf 1409392645)) (node (lf 12617859212) (lf 8560280149878373056580) (lf 12617859212) (lf 12617859212)) (lf 6510321749) (lf 3195173)) (node (node (lf 13892722831) (lf 882782500563746828) (lf 13892722831) (lf 13892722831)) (lf 12953559227) (lf 129757943210180) (lf 3506557)) (node (node (lf 466965) (lf 103365233573926) (lf 466965) (lf 466965)) (lf 7315480589) (lf 13577312605488510992464) (lf 123156577386536)) (node (node (lf 532513) (lf 129756331606096) (lf 532513) (lf 532513)) (lf 1089988771796639890) (lf 68727329235005) (lf 9298239982621621616704))) (node (node (node (lf 11208302727) (lf 127552476479496) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 1062963869054238800) (lf 133603213631667) (lf 133603213631667)) (lf 139103322218653) (lf 3522881)) (node (node (lf 79724190736521) (lf 1062926485658894348) (lf 79724190736521) (lf 79724190736521)) (lf 1581121) (lf 1621353597059760168) (lf 123154966773776)) (node (node (lf 8043618171440365453450) (lf 129753781469226) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 114912858300559) (lf 7852679219) (lf 138550143057966)) (node (node (lf 19596607492) (lf 7748542335944778924082) (lf 19596607492) (lf 19596607492)) (lf 5704818709) (lf 2105595) (lf 8855401038958056620110))) (node (node (node (lf 92368641532036) (lf 7453151215494289850380) (lf 92368641532036) (lf 92368641532036)) (lf 9076653869361651925142) (lf 6510321745) (lf 3277139)) (node (node (lf 5570453523) (lf 7305712375291212873748) (lf 5570453523) (lf 5570453523)) (lf 15302557893) (lf 16040943819) (lf 131951865233436)) (node (node (lf 121508719763613) (lf 120958627840056) (lf 121508719763613) (lf 121508719763613)) (lf 7584096337) (lf 2023655) (lf 1687630)) (node (node (lf 3825541159) (lf 882806689819557944) (lf 3825541159) (lf 3825541159)) (lf 118211661586583) (lf 8657969249) (lf 860285395295158292))) (node (node (node (lf 1946263563) (lf 127552744914956) (lf 1946263563) (lf 1946263563)) (lf 138001394393267) (lf 1990887) (lf 3285391)) (node (node (lf 117108525670533) (lf 8707745989688981749780) (lf 117108525670533) (lf 117108525670533)) (lf 1663051) (lf 1957999) (lf 8265123215508996046876)) (node (node (lf 1319055) (lf 13154287684) (lf 1319055) (lf 1319055)) (lf 12470404365078758055954) (lf 2056315) (lf 105565330604086)) (node (node (lf 1400875) (lf 8117504244514963456060) (lf 1400875) (lf 1400875)) (lf 138003542139083) (lf 3285391) (lf 15570821224))))))
set_option maxRecDepth 524288 in
private def p21010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc3388686950f143411b49a98a2e08da47dc8fb1351291e41983bd1085288624d82de87eb16041fa46a38b4219dc33642d7856e0b5a34ec1ab15751a6e01d803d0321182e05c85210c161a2234bc50b069911462c084508d1f025405d4685814208ca341c6790a4119fe079854b049519ce003800f020d16e601685b884830aec120466b857a2baa32fc4890cbd0abe1578aaa8cd311545834641863e288215ac5890cd508b615a822c89ab0abc56d420589aa0812228c451157111860118a86889f17942da42c9855e0b22159c44f08c10946159825088a70abc52342c5855e0b12161c2af05850b0615782c087ef11441fb433988a60ce231fc6410c7d182e320860a8c2f19cc30b46598ce61962319c6730cd1182633986088c4b18cc31246798d0a1a0a070c69d01c119de34e869a8ccf1a7433346658d461992317c6a30c5d19d633f868e8cc719fc331460d8d2e1832002c6970009196e34b865a88eb19dc23a460d8cea11d22fcc67908e9038630680e0800b17e400242b180620f441734279856209e21fac45107e92b3615c8b0085af06cc16b4aa585722a92033c4d500cd2ace2a58acc951b12445464aa3835a2a8a22bc4571565040e15e8102846b0af411a434f88b60d3a1a4c45b06910d1e22d8346869b116c1a6425d85760972130c2bb04c1098e15d826285270ae4149428d85720a321f4c45907d10f9e22c83e684bf0aec12f43e388b20f8a1f2c45907c90b4615b82d0859f0adc167446b88aa11aa207c457081d102e22b840a8813115c204440d88ae1032234c45508d1119e22a8466950b11645424a8b85762a2a58ac02f14e12c4e28685368d2b035402181d68c3703a408341798c3605e2316c6950c5929de53b823c962314342984b0f826205a2348c6490d2118463088690961b12d425685749617012c25b82fc961302940508012960f10ec23548fb87560f041de88fa84d309a413582670e152c162c584390b6909a63bf82690e212c0e15e809d0205186632086189603163414642e580560b92284c5090a0e120a454c317066222a257fc5c10b8e16c257ec5e709f216ca4d4c97f11ba0ecc4d44afb89ce120a147c2b9051d2be607483a095ef00fc0ec44b1896a12c42ea4af581d20e7a552c58d051d19ae2f38aa48c0719ac3014af3895a0752116c09304590a4615c829095e30ae42c6829095df06a404680d284730af411c4aed891612fa575c2350a2b1454288848285af17dc16b48b995d62bb444c831711712bb65758aed062a2272576c31b15d7229c452832d11252ba6194832506262832573c8c9023a20ba572c5c70b7e15ea510c31d06322882033c067040d192633586488c2319ac3084ae388f211ec2cc4a65896e2992570c499095a2b0a169c2b70bee06cc1694adf8bee06cc16a422b8a060ad4049822a95bb17ac16a4adb8bba0b1256cc1af05a916e604680870b72010c0094ad78c4e187256acac30bca1752236c5f708d918ae2b785710ba90816033820481af1a5c31540d181ae05fc0684ad3823a2332236c455036611b2568c09f019d2b3e0f08920959b03cc1d146018c021912565c04501520bf2120c01314d2090412f4ac980de0c1a563c133025e0c1a562c45914d6004c09681908c531a8c314465583c2230230ac69d0c2919363268654958716242c38482958306bc04e80d4956f01bc1844a31933e0c5c4c64a15856e17c413782d6915f22bc50a8ab7141122be5188319062e22ba518ca310662228a55fc4e3060a2af62c7848295770adc16b4ab9824e0fda55bc31f062e22521a5c45b01520d2a55ac06f06152ace2c7838d08152ac621c82ab0b6d2aae22781a715561184557c63d0ce319cc3384aad835e0352555c1a705912aa60168a7900252a9e15c8595154b141c2ea4aa388aa10f42354aa180620b8a54fc54b01e6092254ec09d02e706bc066417182e205ec0b94a9b891a06f201cc4a500720bc254cc1bb0d33014430f86018d32180254bc50d0a692a5601681009527031c0484a9181ce15f60168161020115e62be85c10af12a3e0f681ba951b00840df4a8b8ada045c12f4a898a56149c2ea40fb876a037407d4a87892a06fa542c56d022e0f9a307c0fb0c4219fc3074a83805e0b8a084c50b0a69040e286823880bf0424005810280bb017c003805c950311542364a7f895a07c412a8a7d808e076229cca79020114ce29985c30a7129ee2738079061129e607280e3032129de31586970d1529d624e82e28697145c1a54237857a08da526c45b0a2e0d3a2dcc14902aa021c0c880e3149916de2db85bf0b712936048801302920554526468188b60d2a326c6a30d0117ee2fd864c8c4f1a5c3134a73863625e232fc67b0d1629ca2ffc5ff0cbd19f625082ee8bfb17f433e4a73897e11cc2a7464f8bfa193a538c49b05c508ce15e823294df128c25f4a6d8cde181e342860694d7044408a801294d3044c087801285ab0adc16a4a678a6a126429b4a6580960762163c2af058d298e073824894c3014c02a801294bf04bc099830a94bb29744f1833113ad297618f831913b9296e0bf818502dd296623f823f03b5295e073801294ab25bc28d896c94a72944360c7b906c21b02528c35f06aa1e8a527c043149b011c0c84a4b805e0b9a524c02d020d205600d802300422052523c1a70589) (ReplayFast.packedGroup 6 0x71c0e285f9000a134403082148fb30efc36c4743900e1fd43a18745892e009460847438e860efc3ef4743987e0efc3ec8c330fd21f8c18b87e48d9f0ae415d82b70e861d1414b86ce900f30f424b8495100d30f65d187db1006302c61e8460982f009c60b4c49801600440484c458a7a155261ec7fb184314f41da8bee97470ae415d8ba28407071c101860c8fd30ae415e84dd187112f6250851b09791f1615c82bd188d19263f48c2117ca1f146228025092e0aec15e8af303ba06f4311864905760af425681db001e001c61e8104988b312440347c5988a0aec15e8af303e61f12624cc4505760af457981f318921f16090811f0f8931263fa82bb057a12b40ed800f000e2bcc0ee8c491895180600e82db0c020142625c49316a700945a94c49874a0412623c227043e137410a4c4585760af457981f10fe101fe03f8004988711f427e4c4187f20e6a61fc2b904ee1d3261ec3a505b513be277860c96a72d4c0de4c3b801e076a61cc06d042930de0b38220986b0c2419a867c96e3128400d8b7098670ae415e8c3189ce01e410a4c219842126c5f24c2f96de12f2616c4d30c1930ae002861d037930a623e830898431fa461082e2983f122460f45ff8bfe1942613c48d16e1309624a81bc9847178c20982ae96e32dc40dd4c2185760af400381db095a2f9260fc53f18191e8e2fd867c8c5318a43d183570d7d307625b804b03b5306e26d8ab49833126c5504c1780ae305600680909827126c1584c1196a606fa607c04105f530361e085548aa3188433a855098170ae415d80f30a960932604c4db09f9301e24d8bea9497126c5254c0586d603523a8c2970ea1300e00881049803058c5244bff8da61b4414c86e097fb128401b82f097f712ac17d4bf98a82037c1c04bf781d204125fac74704ce1d4a5f9c5c50b9e15da5f8c1bf17df15545f6c6750c412fae01582e297d314fc2aa42e589360b925f3c2bb056e09d25f2c5c50b9e15ca5afc36716bd1a5e1b5869697c71d4c14c874c97c31b543b5829b0e992f7e2f684cd0a6115162a485449733004c5848b98836f008c0db4bdd8102065c0a34bdb846e08e410681cd09052f662e083e897af06c41b68b5e97ab137427e4bd38b8217342984bd1827a165c2054bcf8bca15da5e6c5ef0aed2f2e04c809b00252f2621e8bc78bde2ae258ecb1d05912f162b582628ab717bc1b98a8086b70a9c16a4251834a0d6c5c3410d8ab604341284bc3835e2efe1398bbe9783125c16d4bbf8be22aea350c29b0d412ef60f589b0977720bc0f68960955329ac1f44a3580da2aa2506c8b90c8228341988a34977303c407681908e03108421184130e012ede015805a976b0e1c1f14b7f869e0dba37ec4210846107c37e46778bba160420c867696c30ae4098819094b304c414846bb94b22dfa348c51701520d3231ac6910a9d18a61a983610d7508ae0d1822b0bc218a431a82c88d0710b427885d903360d7c5b086830d452ece05281d104712ec61c383e697532ea409b8244973b145c5ce4baf93520dca5d6c18b04c52ea654f8ba9048d17de2fb846a97570a9c56f4ba98a92102a5d3c02900ad2e9609680fd02d52e8e07382449743045c1f446a38bb61a8a5cfcb0904712e7605482389737003c08046318c2e18c2350c1250b061a840a346838cde16f43414b99841608da5aec29f16b926a605489a8972f17f43224b7585722dd25cac0290d36004a5c9c18501a92e4601582e0971f12cc17d4b8d89f214d258bc1a7162d2e2e0738104946328c44ba4b89836217a45404b3d8bba13c459e482990aa078c41446678cce19b2163c2c7028e185c31e4b87812a02e25a9cb5305b52d7e2f98a8096bb2d7c10482d502f605fc5ae4b858bea2b6221fc5e9087d04be096812f14c12b160448ac4970707fc13cc12504f12e06096812f002509e614d827895bb06bc56e4b7f84b2092232bc6670cad2df609680fd02d92dee43e8873062a21da5bcc31912f92dde2b285d48a0b0c04282833896eb164414785458a8a17525b9c5f505a92dc625f8b6f8bfa187a5b6ca5f069d2dae020805696d32da4197831d12e52da64bc831913212d9e272821496cb1654148460b8126140c3054b63830a2bc25a2c19716c20a6c5a24b61884a176c1594b5f841216fc2e18291030a2ce25aecb390b920a4213cc58304f12d6e2ee8677858e168433b863696b3027c5774b57805e0b8259ac5e116692d560d9846a96a7189432546058c5218125a8c43108d516162c2830107ed2d3e02a808b01a12d362cb840e969713dc2414b49811602140094b47881e10341c3844c968b0494212819b0cda1854040814696870d9458b4b41805a024259fc591026a090c1494b3d8a062cd259dc09d1673082411b4b37953e0a4a59acb21166718fc29045bb89e2176421681270b020c042d085bb07ed1a862d086198c321a82598c21504452cbe04e8aee965b00fc0eb46a38d460aca595c4ad03ad2ca624e82de964f06b45404b258266103234fc4b705f516ee319869e8a4b04f42cb840c8a3f14942dd851e9647066c1594b2183322c7e2f082c6963b182431e4b1b813a08da21fc43f15712c6604e8a86962f178c1638aaf955e0aca583c6790a452c064bc832510f91a2619188728c7f18fc3444aeb836211aa56dc1b115012ae60d6846a9557)) (q (ReplayFast.packedGroup 6 0xda40694d018bc20b1267fc07519e533f618c88fe99f333e42074cfb813e0d2267cc40d071e113267bc09b00990e661cc854c99eb172410b828f19e52a6601b801b153133ce270821499e331441b74cef835202340664ced95d60dba675c4af05e9322e0be8c8a99d3026c089804c99cb11dc6724ce7801a001c0e78a690099090662d8240999f05f466746e5832a1b92672c4790a310e462e485cd0a9a0e440094cd98ba617242e885c319b1338e14982ac99c3137c1844cdf813e0dba035c06b00d2064266ec0ef04fa091266dc04505f1336625881da972705ec5c94cd799820f5a666c17d19991a5634a82628c5b12bc3164cd5894e133a669c47f09021462668c25f04ba044c0eb4ccf83160352666c18b01a5332e1c483e69993098c33f8a84989b144c6264bbf83662efa663c389198b0f9c1f1811505f1330e08b8263150a33062a58482997f009c02d4cb58092098a596c3e9196a0f8a095c12b0caf195c04b461981f21b2a0a2c61902891a565968694997b045c1314cbb8dbe03e43b84cb98352314265bc43b07b132d608883a0955f001c17c44538bc62abc2294cb38862103252ec4a1184d22262dd8764910f0da456d488581de0642102ca5d1112221418b8886837708140dd469980362a3c01b86989963045c1304a6d801e015a05aca6d016932be0be8a80993f03bc64f4c9d819a32740684cad97720e82655c2f9014a08ca654c13514c1329e33f8262994b00ac02b47b187da1ec2651c13d0525328602581d6991317242e18c88993f09f41254c9d83620dba64dc5c30b9a15ea64cc009001a016a64bca7f0321325601f803d04c5324e334805e99230c7c19c462d8682012c17c410d8c5a0432647c5fb05e132360b2805e8d0b0cf453d86849917062c0664c89887616c255dc1af1575321e5dc83a2990b170c2e6857299070cf453d4c8180821f6263fc09d046519e633786790a3931f60bd8185019928de5138a37063222fa342c5190d0a0c2263dc1a902d131e619e8ab698ef010417c423d8352033206dc0db0479093623d847704a61d3c007824c81f70ed407d47d780421f5a5edc51517b52f062478bc08d77011c35d4c75877a31c2631c4a718c5161601081ba8a0b008c0de4097812e1412095c12b0b092d0e0d28b4298b7044c62d4a8f80362a3a334c5e90cd1114e2f184528d2f027c34b4c7382f606140694c7189260b6a637c3f9061531b653c8106974315b45d04c6b894e12a42ea435b83560d6a411c209104531a60368069046d102e099840a98cf06b42344c6580920bda631c4d70932120a630c1f500b9317e25782f898bb01140c84c5b839e098262cc7bb18af0fbc3d64c558352026c0c8460f81b6183a3e3c64903c21f1a629c5450495314622d809f03211b4e36980f90ea910e6273807908720c2a627c2a915b931362878482855f178c15745f7836617da61fc5c30b9216c261ec5e50ae530b60cd8146847b14fc11e4c2b87ba2fe2307c0230c1e06f253bc0db0a7e29dc60f4c1188c2081656b82049527009c0368a92981b2fb40de4bef893a2a0a276c487185912ee27684ba95db2e5c5764bc18b3a153a5bdc01102012dbe0738100951f12345474b69805207bc583c03f00b51e9e073824a8403125c10046118f4e0fb43d440fb8a7a184407d4a8d893a0ac248cc481074518463088556922f2a0c06649118592242e583863a920b094c13a490389b60c12434c04105ed208e2cb813d0521206e5b48b7a8fdb216c468831911991a7e025869e8fcf17b42bd41e583ca12fa3efc48918191f463ef84950fa60e943f3853d0fa11fae267850b0c551fa6256874e8fcf00c4015881c8fcb0fb43b347e38a5a13f426c84d70c551f7e01588428fb312ac17c47d78c1e2a323e9c05105bd1f465f784608f9b136c18447cb8a9e188e27884ba897b139c18542ef890e12f45b781ba80a300bc0158031002a0024003849d05ba126c3b083ad00a10b1e155822680a30b1c02883ab1045014623c848508ee1f2c3e680510756242c0f6830903760cd430e85fb05de241419d832b1221180e221844d070b04cc20740519232242429e81ed151e0c2c184861d0c460fcc19a85fb0cb6180c177890305f60cec1ed890f070a02c400180508f9b0c7c1d589188f970eac43442ef894200dc177474f84a607623a1c58d0b650dfe25084be85d70dfc17545ff8cfa0dfe2ff837e8e57094c12446cf89e21eaa2fcc11d10350b1e1d683ab122d08ee23c847706760be40068308840300940df41c7804a2f02030c0610fea071624b8025074a3042030c7f500c2201c10087cb077e201c3e881c50f9a036c24b80250c920ae415d82bd0e921d3c398823b038606f430e8625038d09de18b87d6838b036c1df864905720aec15e87490e9e0714398420184020efc1de87e68407066416342018402085c3f58497004a06fc310867517d21fb2100c2030fdd07161008497004a070c0e28c2a8407125c012820281bf037c13b4203837e080c30e42778a820e0a030c0610fe5080e32482b905760af43a4874f0e6208ec1014061900e06040c387430fa61f443e58169004a125c0df861d0c4a01820e3c64905720af40e3406181b61b3c3ec806104ee17e43e640618c920ae415e872b038a001403087c48bf3192415c82bd056e08ec14b872d038f) (q (ReplayFast.packedGroup 6 0x1a026c6c3a505c1362e07480128c4f17cc2334207893a2a82094c3d11ab501963138065040e04a40024c618bd60b425eec61d151d194e32984538c4a2a3a0d3c1a708a52d7e618868096bb0aec2b185d4969713cc5a544bd80f212f255ec3df18a10db6025836c949f132426284829283293c0ed40a18bea0284588881989ee13cc1584631809e1ac21b6c4b705f10ac66bd8572837715a41f440a18a1a11b42968bdf0a1a0b5c1b68adf16ba0aa40dd80a10bee126c16f842f074a0ac458a8c0705ae115415b862b0b3214ec40a8bf086db08344a040a18bea0d6c56f82a90a1a0b5c0d985f708aa0adc0508a7f095a18c42258819032202941b64819880618aa318c2d714fe0d6c5ae85f70366115415b842f1282082c1178191027e03945dc83d6814313240504279824a09e43188bdc814314342fa835b15be0aa416b85f708aa0adc050844b0c56131455e40a195be2f5c2fa835b0a1a08d410b81b316be028416b85f7085e318440c4bf1892a2fc26c4c04f0d8d206638386d50eca1ac43af804f0602020440c4c97992e040a47fc91511fe0c5448440a194f602841844d87935a264418f887c9b0b151c2a185d49b031f3453d80a1814208da66dc3cb165130063ec84ab19b6012c0814b55895a07624a0c235046e010c0f884ad06db09bc0ec41bb8bea06ec54b8b1106ce250423c849b12fe26d45aa836d085e0c1418b8996928306ec4da85f5152e0d9c588894112fe2c5416f82e311060024199831f135e265c2178306928306ec4da85f5152e0d9c1968331062e26bc441899706da10bc56441bb95be143411485f5180214dc1b38d81046e02843e684f71366265c4a081bb12fe08746c1c319110506ee2468beb17de2a84421881503da06ea6c0c21915bd3006296846c86db2b7c2fa8a9716220db4510897f1b02220c0b38c491802283c3a24d81944226d4198897e9aff0aa456f4b558bea2d526bec5ed152d35ee2af855d0905344e27a8d1299932e1410b8b18963b068c58e4ca78ada329a08bc563022e33226bcc43b08cd35de2b08572963b2c7405d4d7586ce142c2f985369ae717c455d4d718bca16c26b7c3df00920bea6b6c56107d135264d783b712fd35166a281eb1a910b0e28082c29ad712cc2ea4ceb8d3e08e428b8cea9ad317bc2354d6780262c2401f82389acb1da4358835d0ebd358e23f8cda878b0f144bc89af0792235a02cc059007601041a64d459a8a25826b0c04100b1357e4d2897b076623626aec2a715b1356e01882e09ab3138c1824d57888216da6aac83d063620da6a9c5c90b7e14c2653c11717422a1463c8ca69aa316fc2e3857294ab29544b54d4f8b9216fc29a4d4d899213145614b338bde2a02161c5e116660b0a6a5c5ed0a6d18ce0158b068a3b12ac267433989b218aa0bbc3010a02176427884190b02147434386330cb20fdc0bb83388e2b127427e470d8e1e1b1c14b87108d8b1b1438a829b0e191e7e2ef85db0f3d34ce1e487448d7703ac35d4ccb82c634ca352c19d0d4932ce2b28cca9963162c6594c75803a31d22c2c4910b0932862b68cb098f312dc65047eb89be31e23f1c4990fc5116e22d87ea9a93077c4944d478682317a695c5271a5535160f1891c915f258c4aa833110dd2276457889d06460cac188889293af0c444eb4d438016003c02d4d41894e126c2674d3587fa04fa507cd35077a0efc46e48a7818e089a44ec89d06260c94507489d913a0c344534d3f8e420d7c38f4a778e8a25d24a5c9ab135e252c53b88d6914712745f547c1862a228a39ac41b08461f02366c7350e720a5c3664d3d86520cbc4ba43c5878a23741e188cc878b0f1c1e2897e9a7726740f18924963f14a40684ad1833218fa555c1b106d22b42497c09d019914862ef8aab0a41244e0688c7d191633c231fc63f1a4919e62ef8679056523c60f6884091df12bc1a0851891d72c7c31fc63f1a450eb61d683bb1481213e1e083b90756244a3dfc3ed0f7d20ae47588f1076223ba412c1e91049209e497882703d6077c4154827904e213a497c1e903da07844974d39936a0f2446d482783c6209a69bc1e3184d0ed61da83c9076627aa1dac9df076a276a2abc53f0aad34d64bf83c1119934ce01683cd0c3534be6998d2f107d34ce0f681e1125134c60f5883e9a5f07b40f188249a5b14f42ab4d2b894e34a624c84ce94870fac3d749318a1e2ad467d4829905207b40f0893090af0ea41de88569437290c51383ab1435290e1d483bd1485343e2a58d0e96430c4419189728dcb067c372490b8bc2242c59046e583421b92693c5cd095e33146754cad94a21ee22e8c5d30ba232b2692c5e10591348e2f085209a4318fc58f40cf82fa062c06749fb93f60c8418789ec93f727ec18689f09a3f03cc1eb45a18b0604940a2c1450b4134765d8844899f304dc67c4d1b871a113268cc4df067a0c12506c5d30ba2138410a8cff00e2064245cc4350b61190645c8a0d0c820ccc1978a0e970730c4111462f8c5e2e0a592c43b0b6910ce2198b249a2f01b411046a5833e06543524d1589ae13f2689c4fb090532a66548012816b02d41594d1198922a52687c0f30741343621885b09a170ab41104057804e015a684cc1505f1341e07483d2982b001c60a4d058b5e2baa654c5d30ba203ac4424139827232a2681c1b1013e) (ReplayFast.packedGroup 6 0x1d464e7875095c7158c6e145bf8b8e16fc2bb4a4d82ca0f5a337c6070cde0aca0d5c1ab0c0926de2c189b6942b060c0be816c93c3142c1a349df81522932168c26f05a1276e137856304be05f450a49d588ee11fc2628dbe84bb158c12e8b0d19a1274e5ab8d5b02d527465328b9c939f0a745ff47518ea22ffa203c407027e0aac57149cd973a317c11c49cb8b52168c2ea49c99a3a11324e3cd850741270e1518b0e86b30d6438b49c18826108c20f86f6937f027c1b580d2937b326410a49bb91e6088a4dcc0610fea20261988319101126de212819b0d4523d62598561181d23ce2728281042923a664c830891cf01045db48e5808232fa471c4d709b217522ffc5ff05a9238623b8c428adb15b466148df93f627fc4f7832f1119231e2b18bce918b135c26e8b1a9097058c63347e1973a33843f0484981e62a12423c31713c11f8653d82348fbb0efc24747d387161f460888da68f970ab4113430381460c0a3a1c74311e60ef447a4743877e0f044fa4699973a29ea33ec5eb0e8519764ed83ab13bd194e259856105f9194622684490c9f0fe41eb462399f2112206cc48101b117fe0bf823889df027c04c83088977345c11344978b82173429b430386061a02247c49716a511d654f894687ff17942d985c718790bc64d083bd12e90ba604e823883cb1f4c1704179813e142c1b5868082ef0d540bb410b8ada32f207bc21101c3165414940d9841a19aa057c4a303c902b61ed83a2800b0014198894480cb138c1ff830a80c713246bd40518b8e16ca00fc3ff1ab1005e0ec8af3008608da002c333000a007c00b8d5a803f007c463401795420f4424d89d0800b03dc00f831f066600140288017090e239c1e588e905ba2392002c333063e007c06c80f7002e001417488e4802f121c6ad83d1079e274c16e89ca800b03dc01b8017003e0ccc47387e10fba0dec1fc84bd118a018c269869917ba194c00280af015a01945fe810b01c205e2175c33507e60c12174c6531b790b761ee84a1075614f416e800305e219442fd864f0cea19ec23a84bb0a9d03de00f832b063e0ccc06c80f700fe271c09488e281ef237c09489b881b3270409488e080ff08ec19d82e3000e002461482f8803f0ccc18f832b108e0364004807f05d20e9400f82e305d6123c11d80f71391123e1d280f713750bae00f82ea85d30b8c17483cb136e271411d89be85d336cc4e342dd8a7a128424783dd0702197432d85fd0d161f2a03fc951108e0b741e580d900120e94230861d0c42187c32d86750bfa17fc31180dd0a7a01fc27782e90701188e53889cc8bff123c6e644ef891e14f42778d2c85bb0ccc4e98333108e0e94247811d05ba126c4e884610942188430f86750bfa188a1c1c33b05f1036608e88470666036423c82dd07962fac42487d105c50b765f5884a81b3211c19980d905ba2fac08e884b0796212216ec0d905c604743e840d9908e0e94195831f0666126c16e80d9002600d41c189c3139227545bb830b061208ec4e783f3066a26ec06e83dd0bfd0e0e42382dd01b2004c01a849b06560c7c1998383137a118430e85fb0cfa0f2c4e089d1186a36ca33ec49b137e2734184823b066a19f44db4db3938208ec4dc4383908e0b7406c8013006a0e9403fc0dd003e11843eb807f0c390366423849b090a11dc1d2801f063e0ccc6d980d9137e0bae4e180f78a7a2fc206cc00f01b203dc185830907e603d419a811105f60e0c4e789d5137612841ee82ea8707118430e86210c3e196c33a85fd070627344db8dcd8942188a6d9c3cb071e0c2c4e04b77938631bc4e94847823a211a4dec9c7137a31bc4e24847863e0ccc02846238c461562350c3f90741014616f8b9105c211e442588470012014463788488c17065c040860a8c5f10b43508b7709d6184c31782209b17099c31f4b77824a0a6c0a3469983da1a6255dc45916ed23ae1d2805f0789199e23d84fc86bb0d74475441d835636ca0bac3d918de0f5a05ec0291b1502de05b817501790eee1dd83b911b9080e2ee8127083a080a1fbc2b30cce0fda539c31714e5289e2fa82d0923b0aa463048bf8bea2aea326c1af142918162f882d48c03122c300422d8be20d6a04bc64d012d02ee0e180930a0608b430280ba9057077c0f0882e904b209448e43b5876a20aa458ca27117e227c19188b09b9725fc4418325134128fe24681b8944f289c1928331147d289e513832b142d372626d830a9b8f131c2658482916b0ea41de88b49b8b06b45994dc3899a17b4138857a910b0aec08788851b83158c12f4dbf8a1214c23d0cd130b650cde19b83dd0f4136f61ee8bfc981b12546068d2c870714f41c14dbb893a30226dcc02f012103d609b80f496e312340f68b709b6f15841f14db589560bd26d5c5e90862119a09dc13b1b55364e0138d929b670a9c5b942cf835e0b3a6d8c1b108d136be2268bd09b5b04f42cb828e8e5312ac60746ad8d5a0d8c39446cf8d9e1eb26d5c13700252dee0048b7a9b5315841f3817d1665369e2b083e69af317a46bc4adb8bde2b6a5a6cbeb01a1164e09e8b4c8b1f163c2c984829b4b027c1a64da380620b9a6d0c0770615367e254856509053676017806f0121366e2f78466828b03e40a24d998bde35da6cbc1eb037936560628c509b2701bc0094d918cb619826c7c06900de)))) (q (q (ReplayFast.packedGroup 6 0x2b160418ac48b2f165c6514e83826a064407582929d0336141cf4e7f8302063c0664e7d9c4a074a73dce7700d604fa73cc4b1128130ee61d82489213169c4844e77819203040c84e75808607623cdc00d0f350fbe38f83ef0e3139ce23f839e9ce3054c3204e6f8bca2d7272ec50d057a17b46bd85d4957712c40ec4565953e15923cec59109051e6e0038e5c8ad32aec2b4848287d70fac3cbc79707da1e6a1f5c3ef07d61e726fcc7550ee637e43b743898a9a2ee41c48118967f2cfc1498e6d8b2a120a67ecbb9073d24262d685d490cf33f4484485f90ba219c18b885e8ad712bc17c45678ad6159c2414e6b89c61752444c6d50ed61da4444875e9cd3137424146b586be1ad222cc4590f1d399e2d285ab0ba90f8602483e09ccb29845e5807a9cc729ac63249ff9af615d24fdc9fb13fe27ba730c1c10c92064453489409cbf17942d94e5d801e359a706c1f31c1905760c2817f02d905460ae8151032137366e687709cb726a41ba4e5988ba0fc272bc119032127fe4fd89fe9cab0af411884ad1ca527fe4ff831513f1394e6bd8ad49ca311dc0ed4e4f8a5a0342726c1af01a5392e1298c1c9c93334c6314e478962076a722c181031e034a721c21109d139062e085cd0a691f5e075811881bb03743eb4e3f892a141238dc71b07da1c7a71ec545049137ce007800d098a37ca206c58f081938ee14582149c73163c6434e37857228742ea4e3594a21da25c7cd7d007d0f861f08b8e9c6712646044bd988d2119c0be8bd89c6321cc4ba831312e538be5a68533162a301c0684b4d97de12745a64a3194622c844ca830d12f938b61b581089c5717b42668b109c53028c04c837680b3369402c43598e421aa438f8da506b1389e24c851c96a317a45a84b0b86762c2a712c04700860642711c0f30a961caa537c48914dd388614281909c3f00a429c4e1d80ea064270dc9b303da210a70ccae11a2d385e0c88b810a71385606280bf1c2206422fac5cd0966378c17c445588aa17d2591c455164512be22a84ae868b11541a248e388aa238a4e3c455138d272e22a89ca910b11544424c5388aa314a64bc455192d01ae22a806a9b0b11546c2494188aa250219cc45506712d7622a8b5c98db11546364c5588aa3152635c45518d51f8e22a87e28a8b11542a24b6188aa2d8251ac45514692ee622a8bb8972b11545ca4b7588aa2dd234dc4550d350ad622a82b48963115425845b988aa16e2315c4550c552b5622a8ad4951311545444aa788aa2a9a29cc4550a7129e622a8a788bab11542ea419188aa0642698c1e91a61321e22a8d85190d384e6bd85769c2311540a485389c1f115459182f89c1b009c583403f807e07cc59547e588fe11ec26744a5894a18323c6c3ef148511661f6878c88ab115422c87638fca1d8a276c53d09d9382e1e88c8c8fd307c43f44b9b800e2e6a704c2270446381e10882ac9c0b00a40804e03895a133a3d9c7b30f7538061ee80389bff00845f84557892a155a3d9c3ed0f6534de0118d369bfb157c2ae85cd16962f7a6fdc421055d2e362f38b8c85870d541614df98842069a2fac2b70bea36126fbcc79174115962b2811107c9106621084190ee93176199897c8caf0d842108b168603195c1804b23809231722efc5df164537d65c0816a87ef02a4675419b814e004a093c12703360fda1a2c4db093a12ac171800700120be417d830b068a367c2c78a890baa17946dd456587c62e842b28248809b12b4255804d002537ce2648a1d0b1e04fa6f8c283055937be2c585b28b272adc2c94d6b879a2bd2261c2ab02e1130601880e9079e0412237c4c308de1302257c4af1ad537b62a383fb074537ae0118de98a7e2fc255ecabd0fb1379e2b087e68313061c0c44cd788f6335a50cc3b914310c0620c83008a47140c2914751857e1d42101c29d040522e62c588b89b2f12346cb4cf580da33d2663c565198d0b462f882d09a4b068c6924de58aba30f23cfc5e30f3d0c0e28783028b430a6c2d040b5834a02d266bc47f19ad24c64988da48483159c1204cc788fe331a39ac4290e690eb61e083ac9bc7027c3404ad786c220aa059c04f0165247e2f98aa28403078448f406780ce2b5c1004b1d812a2c726f0c5010c7d377e1d183d486bb068c1ae4ddd86be069a6aec5f11ab9376e0d886689bb3158c13a4dd784e601726eac51719c12bde25681f315ed301604f8c049ba7058c0378b409ba31eec6e7c42d0ddd12fe251848d03c612fa6e6c76f06ca1aca6e1c3bb11ad36fe3b38db3855e1d4a6c8c425055d28762c88595149d28661de83ab14310e9e1dc83b7074e28726acc40f0812162c2264d238ee60a7436c4d1d90ee25cc1988994922317844884d17893213f2668c5ed162120ae20f82ae812f140c04b8d22904b20ac4124cc38b9216d265ec53d07622fc2633c56304c128de2c682a515f928464d68a73132122a62e385b4913f28dc4548a11063e227a62fc50b0a61310e0d4808d125d2ce60bf8b3886bb14041ae49eb92aa256418b89628cbb19741de83a913d530d66c8838097ff0dbc1bc8bfd813e0d3a5eec5dd16392dde1138223053e0852291c5e10a45225e2c984488177013c05d45218a061482305c8b5112e0eac44f445186c6182a180c30108a12d4e2b18576961f158c5e64189831217524e7c5f115b1) (q (ReplayFast.packedGroup 6 0x14a46f985d48acf158c2b945078ace17b44de8531162205e4283864d044e35ac53381a9114a0ab24dec23f02f2158c2f68567057626f2283c23f0bda159c0bc8563117e0aec4ea8b110a62141c64c8e07844635ac10a49d58bda26f64ea8529099217542a284830a131394111423f8ace17b429a85330992142445f8d7d0a0e05e411f89bd1c5a2adc58a8a30937b03444de82229bfb0a1411046899bfa220434488789bfb37f44ba8331133d37f6195832512f935ae111827b044d2c0e53d82228c4717b42938e8c8acf13dc0bc84f30ace0aec3118a4f0a922a2257ec44d08920ff41eb49b9988e0264677440d881e35ac20648bf95c605e23e1c4cd03f915fe20783cb0819115658a81fc876b36141f3420582720ab20bcc179040a13346fe87e6840b15fc3e18455098a132410282bd0a1a381c72942058f862bcc0bc84550f8608147278825076a14a458143b582f222fc22a84f90bce38b43e18205011602345c68351019203045e78d4d162a13e42f385cf15fe2bf42088295042e14e44dc871f1592069c45c83f9076a1c4a74ecbf31ca5393e0638b02840b08143e18b1f1cfe11540bc84c509922b5472985611c0e2bcc62bc8250e3508163e184550bce05e46a68b030a5208143f885d4840b05e422a87c31606030c0658d43193213e46a68c070b9e158457f8d31146e2bf40a9813f08020812581c4f90bce3ad2297c0ef03211156297808d0f8617b426284c908aa0af458c850d1606381c10d853516aa29f462b8e5c937317b42bb85bf1d39115622a857f82f222fc13444559d66393c3e18af30a5e02340bc88bf104a15fc1108eb706a226e4108845508493ade2f68eb59c8215da2bfc52f011a05e445f82950afe0d44212c4250e3e069c388457f8a5e17b47278e2d0f862c54042857f0a693ace29785ed1c9e031c72081790aed26e62f68e9a8a5f05e43e189b901a214bc74d8e0715e63ab641285770ac21c6a703c20d163126e64dc8e4f044d2bde4008ac786621f3a4dcc7c31c9e17b411184c902f222fc4dc8e071c2526e660385ed1c5a088c53d889d0186032c294864115ee2c0c1518ac702ca3ab44de84e513721752756c5cf0ac23ab274cc5ed0aed393e3e1852b09e605e474d4def8d8e1c8c14e871099f32554192886e8f8705e42bc4785885210b43e1462f8f761e3c3c286ef0bba18ba1b5c2730559033e1b580ce99c316dc6f78444999308747274c579be639da0bccbd702f21d9a5c2c58f0a992b6669783ee91cb37e4691875490a323944284aad94d60f9a501c5ed099a280a44ccc5717c627ea0bcc179099a2262501cdfd0ae522660bc8dfd0e011dfe6f7813e8e6f353457e4179913205e20e1c7110e6e070c3bf48a58bce27da44ccc4f04e91b1674c83d88d471b543a9829d0ed511563a886c482f31a8c13a817919922a720bcc4550d4605e450184c90bda22644ea852904ea0adc315858f1d4a2b6415b8529035e2ab40608b15011614e41ec88a515d323ec3b04aad844605cc04c88f294cf322c5068222940717b444c89f797a615ca472ca0316e227da452cbb9138d226622a852d0c45206627b8d7b0e0317b42b946a38e021a8c22a80c7193214a42968af7160609d415b89bb0c551c0622a8c99018e17b413a8ad9053e188c2988b1119e6088a311c5ed10311156067845d02f211540688085011638bc44c85c919c209d45568bcb0c4633e43808dd8913317b422a80d10a6a0874351cb8504e9115664c8497019e11542938c070aff33845184455892e033c26284c9180e32646a181790bda117429a84eb16961f3413a82b715b211543158e05052a08741eb857f0b1e11340d0870118ae1a5c35144978bda125c2b9469791322ba44524179883a09d2067c5ed02f21a5c2858e2d11ca136c29b8a67030213142b78a89019e32642c7830a9d63032c06181908ad315a42ea4c059a9a18aa4dfc5ed13a90c1e6bd8c3c811309fc123407780ee0c1a041c0830112004a328c65107b123964df869711ca3012757ca01111a0cc44f747c986460cac44545478c9207843e440cf8b1e138c241830b156a151c00680cf1b4e0bea756cd431a613aae0e081d5096319242584bc598ca2f1265acc79095632d417d4e7188fa2ad25e2cc79178a0bd2563cac71ce137de6fb810a9133284c57488989d5308fc13a44258e461c7c21286c6852321440f68a02851b0a4409a8e3d05193a9e15d8a690026064407782629d4b2f5c2244ea3827636826ecc99b13220c344bc48939bb215ca187c329061e0c844494e5787b20f5c0a983fd089134c634d8e56977734c45dd4a4d88922934221495b9af638da0efc92503be256a750c2b903212b3e56788329d3f29e45dc83d69d3b13a40314e9b80c615da74ccded07ad3a5e4b58967061a25a274acbd30fcd37463808dd09d271b5421187669d2338c4192830d10ed21b65e5823c800b21b4002894e9d1f047c090881c9d1b15145274bad831629fc11c4103975a040a742ce8503ed3a2e53482749a37346c2244e898d3632fa489c1af056e244a736c2930b2239b2743c06f069d3a1625689409c7336141eb4ca39c721752553c5cd0b8615da05ec0bd00c22ee2545c5910b2a371a424c849151506ee25581ba8f3b0ae42ea8aa70f392c362e7818d07d1229618688a48aeb2c342ba856303b5) (ReplayFast.packedGroup 6 0x1c6a0bac0cf1a863814277805d019600a402d8175056e1a6c0a5860482eb033c6a18e0509de017406180cb0052016c01e8b61020a09d42b18c9510d21e9c33f814d08f62fac1e940cf82ea033c474cc070af1033e0ba8beb08f2350c451802b180e32146b380cf16ee09d2067c17509de2fac5db803d08f6350c0158b071146033c02e46a198de12043504847833e2442123cc9d11d10896507876082eb283c0ba8760819f032c06182bb0ac6033c7588c9f04960a141124175847e211c64e824702ea2742423c2471a86211c4e883d707b205d41fc8918908f15e412384ef1aee17c413a8ba118522742123cd43047e091c24c8c9d1a56133c6bd847f14ce0f640dd818d13962382123cd43074a0174277823f07b20f5c42382470bde35dc67c4247990a030c1b7834f008223d461e88e105f635bc4e489c30cfe05e63a2817881df03bc0758ea1048d0ff61fe83a29a3b39041854cf987b210ec33388de98bb33e44398c5d12f133e667c832d065e220267cc9ad066221f2205c40b055927464e88d1c91cf123c4b344ef9c9e13bc4cf8cf911ce301c4ce898110f200ac6e583331336268416e8999079612c41734e4f914633e2726c4df09c618aa474c49911d2345a67cc4ef0c5f25d4178874489df13bc603862f0af113be02e862f1b961a2426d84ef1c9a28dc67c4e49893234ac28e8da487930f244aa48e99af62f3a317cdcb047e01747228c73199a392431788e7180e2fac23c8e3711d1392623681af18a238d2317c05d1932372c11f8e490c5e393c6d28d2b0d11393e28e84990d1118be02e8e45199a31cc6e58c9915b6392462881a904ea350c2b18869187a18ba327c64f07b139263e686889c83137c7354b6996d20f1271bcc851b4921a615d886896d30fe447d4a0987f20e7244ac3a5091d1abe44a831d14111ab6356836106be1aba4e1c1a9138528de383826b0ea521a65b48a3704c5144e4348c0f0a26378a718c975134234cc4694e2f9cde09d2716cc8505d138665ea821e9b97372c1894df996ba2aea6f9c2090559372e451864c9b8737a44a34a37805228dc5b74d8b990a378a6c1c0e91c09347e0738d1e9a9335ac12547bf8576158c47143138f7e352418988809a930cac18888768f7f21e44c6831f133d0c4e189899486a70d4c3df4b5b993a345a2dec5bd16b534de2f289fe98530cec6148c769a4717bc2b94ce382fe0d3a2b4cb0d0ad1335e3f08b8e96f3139c10a8dad097927464e88b791101328e27d830693a30c5c651465193a21a421cfc39f11f518be32686510c5d33262258ab307ad328e18f8872879323241e48964993b11f423c84ce992f175417488f286b30d441ac4bd791a626844a383c11bd50f1e46983c713412e561b7834f171f12f46d68c30963f17242a68c4c9633277c1b746c58d8a18aa533c3d707b20e8c21a8d16946f06a45ca4a139a920ef41dc897887770eec6e183c1135d278e28a823892ff1634623494597662e62333c4810ccd237e1ec83d7085e0e8a45fc97f1b06265a20ac95910de0c644aa42838bda38da093c415024d025e1aa809681e30a0c078479d833e1e72187c351061d22ae2938e489133136470c40d988f2036213cc42d04f115262408cd68113152404444b187f20f2c23c830b002211ec1d04407838212c2078c0f1080d211e26d81748f3b140c6c542dd89120b7226bc03f19390a6e1d28cba84f30a6c13c433989ae0ce23cbc8c912aa34cc4b24785894634da317c44d0c5e0f1434ac6fd0f0a1be2326ce911c62263418c88788c5f372c46b8d3312f10ad615a8323108d0ad64f1830d13cd08fe01f805c82f325fc4a28deb119900fe5eb803e819f3254753403f807e13e445285ed007e13e471681790ac60aec15a80cf047e2adc58a84c9098a158c15d82b51ca614a4518423f8992131401f81790ac60aec58f8ad4819f132426281790ac60aec01f82b509f208fc45f8c95197e326472982230a1a28dc679403f807e05e42f68566807f05e445f86950a5a00fc0898ccf197e333201fc6950a5a38bc0bc82bb0ac62a2429384c9098a193411f85ed117e370413180cf0f3a163c5a58abf1b0a00fc0688b931426332403e86e51d4a18bc1e98898807f17b40bc82bb0d2a149c2628b4b1b0a158c54484c9047e22fc6e080cf157e098c1b68d6d0a5a38bc3268c95197e2da401f8e3911f62c64597844d04321e5c69188de8d2b05e44558113021e2d240bc88ab0bda062c0be81830d2a14a45ae88bf0576322c64c8223044e23cc2728c971d3522ae2f681790d2a14a45ae83511c5a132426285630c9a08fc15d8dc104c609942c7836d1ada22ac046808b0182032458a8ea5194614e41ec8a2f91f62392455c5ed1c5a05e42b1823f04c60db46e08d6d0992131434a85290f3a193445f82bb115631f43e58a139886315459548ab84ca098c1a882bb180e2da40618eb10196089c6518e57052a23ec6fc469582f222fc15d8695030605f46678e8919991a560bc8563047e13146be85ed0a6a353c32682630d2a2e3c0bd81a901a233d467182208ea31d4445549d5865a266a34ac23f117e05e47208694937b29a412f48ab97c61e4a34bc3290642222a283c30f145e22ac18c8a12861f0c3c34b423f847e141c2f681790576158c04680c1010a022c53480c9032203bc5a485670bda))) (q (ReplayFast.packedGroup 6 0x34bc1328c0310ae21b469786ac90db21b45f3821f10ae09d412a890513ea31f46218c55140d27d612a829509d627d459b8043140d2cde0a983d893eb26a44f7490584ea094c10f8857055a165c4fa8df70e36374422488a890db087c42b826504ea158c4828d2f166e322c13180e710da300e068835108492cde50c827510ae1ab41518ae1994e1c6a356c2650d5928666428234920b241450c8c7d1466299e07e886d81fe21b2519c6c90559286613a825517ce0a542758a1902ae03f407f814b1c4a385c05189ee943324145cd82ad13ea281e47081d693eb321411b81850d9127c61eb8d51166d1b266a88292869334bc14a8d3f0d920594509834893df299c1bb8a53126726740f688388d93113450986c88e4f075c39386728d5b1ab421248b5990a2c2411b400d857223841bc81db1282003409e8dc90c9922a64d581ed1079215e10f85ab102313d427d82b08f3b24bc72d4799856e0ae43a845478a8e20421aec75f0d621d4c1ae87688e8310443a0419b855e1ee437f873c8147028c0cd469791c623bc2ea42918d2e0a423cac5c319851e1e2e088a88f0733b41b94747880e344a05dc72f0ed21ac43a38707033a02ea3a0c7670ed21ac43a98365055d1ce639787690d621e743a946b58ed21ad43a546eb8e0e140c41446cd8a061d2a31ac8b507520ef418c8a328927215c1d483bd03c224ca0accc71092618d20a6c159029a0642281c76906c61ac20ccc0091805025e37586cd012e066414b85030f0d1bae3cc87390f0604ac3ca45038c7e140c280874088a31bac3c587ab0e76114435e4811891e1fd2405c07b14d5154624a8551037d20161de88048f830ef41d4881087631fd440683b110151cc635987550e621dc43cec1a30dfd1d3e4fa8a068e971cbc3b487530f3a1d1a385c4fb158616d237dc7590e961ccc3ce87788def123c4f746f58e161c84388879d0e091b8e007874e812f1b8c37d86f5012e1bda34bc7c10d2e0cbc4f742918522123c4f843a7874e2862520c76b08561b52511c44f15c230f2202c9c1080927d61db83b913e9286650c8a2307522902503ca07077a27c264cc19f0dff140c31f4417882e10a437f4c9588321dea62fc133081102de04080b696eb343c411867e86730ce468b49ed89b63682077c0ef049120ae3b487610ece1d4c1af882a8d831ad4360488f8e861d144f7488d89c62ada1b8c3710a6511160078444881f163c207488b86460c444f6437198be0dc23e0c88b111a0c8444744259bde10923c6cb750f1a1f02632c3431c1d30a656185b297c72c8c0c88e0f0146004a438c87112d602c44184bb780e238723e0cb750f8129460738c528cef068c33b46538ca615ea437c95510de0cbc4af40a79b6a0bec00680a71b921a023f8c55f0fe10a1e1438a5096cb17b41418c529403390455a49f993de27e418b8a0096c301a47434b3f80f2335a392c163168101ce03981908e271f5c71041d583aa15e42f684f31d3507560fb81d51d291b2636487130e4a108c157406b80d60242583cc6704d107560ea82d7146e2c1c0ea8a21162a1324171822704460b5c018800b098a17cc5518e130902084427384e513ba2cfc235817b0afe377a59fc43b05592c1e01f895512c622bc18b8959160e374c5734b07865a257a4eec561179915a625584a903762cb41f1856902fa0fec23543b58376120c6cf83b493b336141cd49458a1a25123c6c211090507564df89d91d6e14a42f685bf0aee2d74031878d03a927662f68eac93af165c224478d841a005a1f4cba107d118463c686108bc3126c6d14445888a3a046ac42b5856a27744eb89d888a317842284735801e1cd253ece8f15cd299e35487110e2e0d743904a65862a265252fc8df19a6321a528c4e50b3116ee39185bb0e3909861b682608cdf03ac12443e187c20d3a128c66f04a1246601f8370922316fc6b848698e8a20ca433c34d0967029c595426199420bd463284b304c1217e2df8b5c8fe3158417d47c196ca120a00bc4ad002d1ec6006800f1a6a2c8a39ac00d027e38922acce250105154e5d0873487d329f41f444718ab211c42a9473594ca29f46b647278296389237cca8514ca0f8c1f284b514f9147624d851c8d6b0d8c35a46af864a27ca205cbd108151aae391871105321c3a283cbe30ed50c3e3b287530e5e1da404b875e85770c3c28382bb0d5d195e4718d16880b1cd437c435389ea328a1a4c6ab0e4e1c4c32b872485770cbc3e0415382be054c0c8405980b20aec15b805b04d21fc202dcbe700b3016c65f803d00ba009c70a805b00ba031c56d805b197e01041a48c07007a0174063803f004e2c1c6b68c850e3601641a98d3a8693016c02e80c715b60d221fec3d907fa0f5a1a4c05b00ba031465f869b00ba00fc02d8027160e031c05f8cbf008200f46b688670fca350c71883530692392449887b1080a217a433c03f0e3634ec71b835394a20d4c656485f91f605e23d8c24b193e37f23d3c13b081d1b7e09a8b3e8a5f056c0a7819081d703ac297460594f20412277c4ef04e905de36d86e10dae05dc36f44ef8ac6348a11fc85f10ce0c7c19888f682eb1ec43bc40cf844637cc113405b993208fc27780cf00522c1c6a1810500b601040ba8e05179200f46b68605193a017406180cb06de01045538bf3069e297c34d46059a8a) (q (ReplayFast.packedGroup 6 0x742b8856f0cae0de436087f8803b003400e82a90072013409a85eb15ba1e542ff826f0d8202ea09ac899089d013601c801d0bd60adc00684990b46064a01cc273003b003424c801d026a00e4155808d19de39fc52d85a30b52064a01cc04d0072087400e800d0ae215bc22787950e16288c2c584ab1836066c6678dd919ee0aec0ac8b48833703045bf404d8072087409a801d001a12642d18d2b1c0618ac02687c70e1a1bda01cc135003a003424c8e7f007216342b8819398d6133a01cc01d01a239fc09a800d0932389c6958e0306de15bc01c4135803a00340f882330326013615282b909ea126410d808501162bc463f8183030a2e4c09a8b49009a33dc4778e52832708cc152800d01e6007463e82330572322c068836f18a2064c00682a5043e082455283510b1a13d424c84eb04ca10442d48c6b0ade330434b83e303361162119c01d04da0aac621808d1371056668383d881e715c4263870a815b0cf43a040399cce01c200ec2330556166c006849906f21b0420b8e270fca380c2b88981124a25d441c89a105e22c1400e8c7502b2190c29e853f0bf626644a3803901e602b220bc2ab04ca15c4263870b088220aa038cb9d043e311c0cb80708467003413682b90b1a08cc695862a846709b4152800d09d609940f8870504122d8c119435b8fea1f1c247426d84ca071614b8416832f1a64618407180e20d3a006c00d06b62b7c0d9821d0552065c54e8c7d11c209b439c8d2f0e0d065e006835b17562b7c154829f177e13ac3b586b10ed21c1c3a685d90e4e071436a81970ed61d8452080f90b410d6e006835b043a244c408426d856e09b44a081fa902300341ad82a7053e0aa414a86c109d61dac3b386d5136e1d32375cb0904650d6e00689cf102223841bc800d05a217c4139835b10ae2e6c0ec86ea90af0de43608e3090a335b43084811801a17ac408479d94f6087a3c5c39b11f51d0610e85af103518d631a88bf075625da21ccacb04710466566829706b9003608c821d06a6003427582650e821aac06883510f161ce469784388f1706c44708c7d1cfe0d223a0c26509d61d04382474f82ca2f1a3a0c119043226a41b9800d1b8a046410c89a906e60d4c00682ad190a2ce4599429189ba087a08cc291023207ea39cc1b1019a026c50342c38ebe1da416187528e0b140c39c450792ce25c44738d33074a017c465411982320a42098c5ef0561046600683530232077437b86a30a0e04c40d681c10c9223841a446f792ce25c41de88e68d5706c44974119852200341a981190bde15cc55c85610d461a7c428876b085a1b5208cc00d06a617bc2b98c850ac20464339c9a9163619ae11b837302fe2cca08cc1c9039607740e08649041208bc2838119074a239a08cc66b00be053407181188cd71d0c3b044c3973a0ba41b944398e221c8464c8704869726a425e89de852313bc006422b941e1142006c00d04561e2c14882190436130c63e8a6718f50a46132800d043208ac10d80d106a21e2c1b7809f19de239422686a30e9d08ae006821b043207fc1328291087208ac1a58d2e84571c4439086a904561c1221cc291001a086c10c81fb06970d2c26e83790cce05a4326807916f231bc1298a6311f60f5c335434b84360864275837902d219342d185a900f212f45bc8439080e10d4129845103b619cc5b44291801a086c10c820904161bdc3c584eb0d5608bc11884dd09d60de43a083a50a0e27bc148834d0ca20d2c6758c6f15091d0613287408f17003426e8ca28def003410482bd043207740fd81cd04621e74283826506f21d041d285030ded1d0628387670e821eb43c587ab0d7a10845a147418e821d3a3cec4dd09f6394a355cd2f173a1aac4f7473183f609c460e472792f607b441946ad8f521eac1af88e48cd71ea435e836114ed023e043808f002500361328353001a07ec6978d3f0e461c446fd871e801b00343358353011a087435687270a0e354452c472786f2140c44746ad838219242dc816301d203f434ac3a70ec119ae1a984c38d46099420bc7690ea61d9c7498ddc880b2a541cacd1101c6039473b42978e9a1d4c14b86d4870b1a7c5428c1c8577270420b8404836b26a41b6866b1ac608ca0ccc441098505a60b48b01133505a669e8873064221e20afc1db04e2075a0a5c18502fe05a2006c15f001a052c0cc81b51cfe31f464580d1035233c20dac4eb04ca06d20ccc14b10ae057c0068d51190a08dc0c2817f02d600cc58489a9088636041c283950c21052e42b821f02be00340ab814b03320aec73f8c8b19e2034215dcbe504ca238415d834983f609c44a042bb91c21c9c1a4419982be087c006819902ae32344d4892f06ea1f3415d41b5941e3734398400d90ae199c470821f02be017c1568d51190a1a540fd8271001a31f459d829303b6003c395400d836a003422689a90f3a360415d469595b209d41278253089a283c34a894a82bf215c35681fb10da2414138821f0066070432488e107b2395c0af8941116a1f4c3b1490590da1ab410f885704e20dac72b89f090db1ab40fd81c10c92087c42b827110da055c07e80ff0296389445a890490db1ab410f8857055a2e6c13881fb10da241647081da90db09c46428237030a3544149866714c51ab6436821f143234bc35682a315c209d2356c85710da) (ReplayFast.packedGroup 6 0x2a1c73a8234877f25d41df88d28cd7275c15644138826325220cc4f9083118d60b78d6c88330aa404b4407880e076a209c41908261dda2ffcab70f390c3e2108dce81fb03f418744278892346c5c240b18162266a20fc41f0ede109c3bd441f883e10843b945cb96e225822dcc4f51ca516d626d8e9d1811124e54d848d185d0e8e2648492830f061c1d141b5982a06d22d1c5e91649168604689c285430a8433e438983160e22206c58f081915fe0648e7a8ad301547324547957a2fea28ac58f0afd124e2f6895a874705ec708416f8306062c405416d970205ba099c0ff01fa004a096c16d025a04cc1d1407393da01cc6e4445196120f1e28a8236861f070432485b8854703ac1224201893a0666550819881f7104c21186da812f003410080fb05460c3c2f7849d0e2a23845f582e305be1efc0038bc904ea076c04b81fa861f0a8c0068201043203ec4d4849d1a2a19aa151c0fb0402087418782a3001a0de424e8d1509fa199c5f582e30d82136440a800b0ff20f1c315845104910a8e00680fb1b760804187849d06f2336c33382e30d82050c00582a304962f5a07dc2010432003424e84eb09ea17942d282df01f619a40988d79030231ac2678baf04e21b3207dc00d093a080410e830f17d620542d782a50b360de436080fa8287225c15640fb878e234c4d08879133619fc24a814301f62662100c00d04020a465f782910e290806249800d093a17943c3879517de151c17180090402366c51184c28a8f124c187800d0bca16d42e583790b1a1e5424e8beb05c61b0440a800b18a60f1a249c00d17de003424e8e19001a12742a38493001a0c3c24e8beb0d82119a2a8c2311655151e21d82de8a0f09c40fd823119b1124e0068bef001a127470c849d09ea17942d182b114422c941bc43c793420f1c6e143ed8dde0fb4376445197ae094c22843c7878e266a044c08919ba39e2233c8d3023a20e2228c8d3133a1e1449243e587ca0f2c5ec43e587c60f942e08cae882f2ca400640b1907a02c443e435d86ba26aa19ccb6f06710e860e58b9886bb20f45b889848673040415680e501c10c3e103800d801a016c161c1f500b1052e73388e080b7016c02c800c80b709cc1d0833909d6052c02d8b59052a0994161405b86a6052c1568417043208741d0833906ba016c138830f153e11061eb8ae8861f31cc2758597052617246d2830e882f0ce420b814b02ca08740b4441787420ce40a5821d18e60864006805506a60ab45b786c8829700341d0805506720d742758417011a2bbc5ac80991796052c62380e71b5a0c3a20bc1dd06a61a8c28343a1801a375c138835d09d61b3219cc27306ba09c419c435d801a07bc1ae821914310d7600681ef06ba009c10d86eb18fe0ea21aec00d03de0d4c275821f0412105c1ae8b2f190a1e6c5d383a086bb07bc71681ef173a09cc3a8835c882f00340f78c8509850ea60058a6c874308d411c821b02950e6e59f821e85f30ae4122405b990a016a17bc13b081d09b610586ea80b7003402d81ef04da0ba402a835304ca0e6c1398adb17ca23d402088e105f20bec5ac8de309b63a8c17b8ccd1b4e27246c183d9078a1ab21cdc00d00b609c4139833986a213ac3a542f7810a29ac6ca426d801a0d4c02d81ef04e609c402088f50ae617bc27588e105f22e7435a4233891e285a054c2ad057202a2100c97f0b6906d66248d9283270ef43fa411983de0162085c5e915d503ce00e8c1c81b307c470140ad88ca118c0a980a9832237c42ea40a582162f12038c3d302b20e8a00ec9a9003900e667580a501520bda00ec1b506da11dc655400d80720034038801d011a03ca00ec01d00e200e40068bab09d6099468b8b5b03e2036438240718072003403880ad043a03ce73f87e301a102b600680391a2e136424c8d15040101c601c801d001a01c42f780978ade2d6c32b82b906d501c601c800d1a2e13740c9821e809b2b4c4194039803a10fc00e8d7f0bd213d4006849909d6099401c84cf0fca34ac70184a901e601340d88adb05d22bac443866906a210442d789cb0ad20ae43fa87f307361c342498096809b003401c84991c0634ac00e804d043608d4056404d801a007424c80391c06013426780f3095234ac3f28e27023212a42f4835b18d6272c2c6846700e21e0a08cca130232272c00887c4845724b40f0884282330e9450983a113961fec1d487f481e717a45a8858b030231aa01cc01d1afe17a400684eb03e200e410d80f3036231fc4438b51061d03ce01c821d043600340f8801d1afe13ac62480f3152a10ec3b0822b11f62e745ba8118815b31246bf84eb046635e405642339afe13ac11983a5196e0d6c2024233989202b6524822a8073003400e85e9007206c473f86ab1a06033404c8d05188e22ac2c6862a8073003400e8039009b16942d785e908ce11ac1b98181015a18aa01cc21f003a35fc27580391af2017c3b0822b0e86082414b4039801a087c0f8801d1afe13ac1b98b9d0072114421d80f28073166c1d28a13141e291c218801b097a18d445f8af90a76154200ec00d09320074026821d0072023468b8d1509b20806100862a8327126468b8d1516b6312426c81dd032618aa100c7f50f3220142a3419380fa1fd40308895149104d641882010ded0136006801d007239fc19c4039801a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4068835118fa0a540f884b904ca00fc15583f509d6126400684f50b5e16ac2d28219144231ac63f8d131ca609c422b84ff15d61b9401f80fb0df619e41f543f581aa0a9404480ad01a207c401f822305020dbc5ce84c7099615bc56a8cf3001229c43cc428184460a9464581b10d5605dc06640d59786022405680d10fc6322c11180d5035208f462185a102ef1d2c506862a81ab022405680d10fc6088c1568d6b05020824108808901a21f8c0f8803f098e15bc3158dc70d0a14642a68aab1a3614946e88d86815b03540448217011a09940568bc3098e132c138856f02ee0a9420084451726333c7368a9f07e911162008351089a23ac472440187b20f5c54f866a82ef2f0c056808d04ca05da1fac3e70c210dee71a8bd682ef00fc0e240ad811203540f8821718fe0234042808b052a12e4132803f036202ac5e184c7099609c42b7857115b611ac1a880c1082219bc20082ad0dbe165c22583d70d920dec0bb8a6b015905de2cb808d00fa12e427f85c90526048c01f8177032a0fd43ae890b0ef90fd60a386130c2a199431b83f509aa1d5a200c351036200fc3348b51121213fc66985d111f61d54423877081ab2c5404440ab8362027c1b480d4811302ac04480d087ef38d445c89308113023404481fb07ee35442f28de50e8e397a1fbc089054a313c0558265007e2e240e2408997860fdc0fd8e2304a602ac5a78265007e2b6c64280891c9610046d282e31c6a0f5c517408983f60fdc0558adb190a388c6678da701122cec58d8751043605d652a803f02e9100623b847b187502261fb80ab169e07ec6678e2301120ab456d8c851b4e2cec7258da508020f5c308440185c60b8423c83d50b261122044c253035e2b0404443f787ee02ac5c98bc304ca00fc56d8d51051e07121fbc0ab1726085c5e18a32870b00fc5a6800c85fb127400642038f221bc43da82030f790736188899082e70f2c173414b807e073435740ab829602ac01f800d02e60a4627a849d060d05ce01f82910019052e055821903f6087463e8c8b059a09c4070c03f001a127410c821d0296003c04d8c5502e60d4c27e8667055a1cac070414b99b2076c25a814a859b321458d4285836200fc0068bef14ea2ca4497821f0012137410a87150b1a168a0e6c03f0df60abc39681a10a4102ae5e180aa81130b3404440ab83f60a141b481cd0192030401f808d0116354464280ab03962e6458d8b3b1772085c53d83ff0f4e1d4444440ab839a030413880c9050a17bc0fd8aeb1aa202341b481dd007e391c73c8035001e01dc17e8e5f01562d5c21786a3111102ae6a88e5f0bde15cc2b0855d0156127c1fe82b119fa1a5c47d87510c010bf606485ef15d632146a8808d06d200fc14a821709d204c424f8b570cd210bc44442a396e22622142c385039a032406081fb04ca0234045808504e20a1402584b70e661cc45dc87d107ee0bf2142cc85044207ec01f82850dc22e52142c285054615947128712870b073406480c103f600fc0458085042e0dbc4d484010e662ee41c24401839a085c01f836f1352023406480c103f609c46a88c850336100415684451d062d240238e25027a15fc1ae4401854a17946b88e471cf2100439a4445811a0ab410b84490cd604f435d8e76839b089c63e81fb0e820734138841f088a06c42f78d511cf111160e68741083e1cc41328c8b1ada088c14a8351007e153c1b7817f190a0d3c0ba8c31054a0c3c6d986dc883f088c04e8209055a179445c8d770e16135a1f5c75b034e1de20e6c74104460734222841f0d560824156829507d600e42b08c3c87d7322c13283511aa235b46b8841107d6069c521876e888b141c00382e0883f1cc41388741039a31f40fd87430446322c63e8445054a113420f835c8e8706c47128742888b0ab461885e51aa235b46b884451c8d1d0663e81a9047a310c04c878708fa0d220e6c49f044607ec1388741039a083410482311ca60ab23a0cc850e811e661118c3113a11d0624f822306a209943a082a5042204c422683c511c91d0660e822318fa0ab461885e517fa1d040d880cd0e9639e2143c545050e17523cacc9d093234ac5ad8d7b13951e1e2d08b308f0b347458c477f8ed613c43b445b38b8617242d9427b84f60a8a3bdc18519fe2d7a3bbc49f05611dd66bd8bcc895f12bc17d474b813226ea056c909015906262c68e5e80eb01d40c484e51c751d0e51082df1ca207ea3a0c03f06dd1ce674281fc8e67012c009472799ca3352386cac3089d0a86150877e8cdf03ac337470b80720d2a300c967106218044b64285850a0a8a370c20903890d7e1af8766861f0c3c3704705962e1d4a337c66f19a60be237bcbbd12c501de200807680a3170402846ed8dda226c45d832d116d1bb63768a25065e2912376c3330662287a364ca5f07ad153e01f86c901a11226244854e8aff15fc1528dd08dc31b84211877a8dbb1d643bd8733167a1b72357c75b055e1de207dc0fb0d5d1bae378842d0f791b3615b8c7d153a39f2364ccdf01991ae65a48c8a8d6b1c842788722866f26944c38337132516ee38b87210b761b1a357c6dd08361dd2356c19f033a1ae234cc3cd02ca19ac53d81428d2f08441104321864225f233fc7c90d5e224233ec32d062e241a1c5c01107162ab22b2cba10ac90be617c8e3c846b) (q (ReplayFast.packedGroup 6 0xe4618184ad104907ae0f587dc8707125400d81e903790b1e0f9805884f30fe425e420182b6319429741c586a238d45ac86c080b713e40e2819900b613d427d8d36838b08041558051187a06660cc82ab038a179426384cb1851071610081c504f108061008b2884f30aac27d819904f2131c38642798b5213d427d8e1283330e0c0cc8279058e0aac11042c7858e2ac40468199070610fc25e837914610b1e0cc8383058e09e60e282788333288458a849b033108065f7820087070aac39b437b965a1e2a1b7cd4d1aa50d2647f867d11fa0c6c47b43399cfe0222181c1dd00b22eea17bca4f1aa10b560c583e0859b2f940448892852304f42cb86bb03210a3e23d84770dc61caa140ca9f17a22ea213bcb9d1801090e1b38108846711a423585f306e5084e102891f06e5081648c836e817318fc31e86090cb2324405c41af80b203420c3c0c1030e39da0b7c43f192504d60d785f105aa0a540148bc3005a09bc366816f026a0adc63e8c8b18a22a740048c4f04462ddc14f8213186211f423c84810ade1584697840d007e16ea0b7c03f0062003209ac02d006200fc006813481c3228c00640bd80b2015426582e30179034e6908522817b02f402c84cb098e03840fa803f06de05bc19e85b5017a034c063822282df034c05e80c70446034c02c803f01c202f41b780c709962f0c02980550466090c68a8bfd043e1ca40b78eb117020812121c23300b2132c26381f5050108ce02c81f517e5034e02c803f017a031c26584c703ea034c3fa8c33046639a426e86670ba63a72119c80904ee1f52069c05901c202f426581f501a600fc1b7850f0277170c70940d380b2015402981f3098e132c05e803f01c20dbc12180cb018e07d4119872911ea2b540698641027604bc2a382f7149a229a09dc5bf089204ec5a342438432320c119cbfd00f2139c57d8197097a004c6bd859104860e62069c6671cd102f605e8ccd01a63204070885100b207d40f980d3017a391463984cb098e00fc119828f18fe22ac14885b9181205642b4429181a601640fa81f301c202f411984c71786132c01f828f18fe22ac7228c73043e16e460485691a3e1a641bd428f807e39a42ae8bcf0ccd08ce581889c842713841098c96817b034c07080bc837300fc71a40bd810a031405f807d00b2014c0ee8a61017a00fc71a828f14f203ac47d8233092a06e431086750aaa2fa429e89c4851f1fd440683b11895034e02c81f501a60a3c5308aa71b1d0a3e02c809f00a6034c062801100fa02f402a84cb051e36943e88728851f17346548b1e81a701640fa8aa700b2034c6d28729051e0e5c3e8428f8996131c6f18dc715f6136c11140d380b207d42658a6106063914263829100b207d426384cb14c20a3c02c8a61013e034c0d48bc3058b088c25d820f05590a465538e52851f0c0c722803f09fa0a0655385b881c32b6c603805903ea132c070828109ba1dd2140c369018e29ec4e840e180b22b6c1b480c70446132c01f85ef0f06087c2d780551902302431a805903ea2fcc02c8adb018e088c2f784cb007e0da43c1821f0b5e13f426c8667181207cc63f8c07018607d416b81b100a601541408415051e2f2419c80e0851f112c0b2811f0fd90a062178cfd0f4d09e627d84cf09522f3a10cc4ab0705071627c800c82ef38e446f41758e1e1b1c35482790e45035606a883e829725340f6882c81f72d043928ab881cb34e44be40e1885e3a7c36440a598f2029206ac11d11b1022606a83850112035401f80e501c203ec01f800d05fa087c26e829109f903ee06080c9080a052453c855903f5038601f808901aa039408680e081cb306400640e184e2086463e8c8b03f60b3407040d59786022407284cb0ae22a8406a80d1172603ec046802d0996131c0f88b7b00be2e6c5b7822102960faa07dc0d115b600fc0b08a910afa017c5cd87d302b2085c5fd862f07ee19aa06ac08901aa089c046840481ab022408680d5035205945e3854e81ab02245cd805f16f6043407285710ade07c401f8223192e17246a380d5050235c421a82a50f0a33ca06ac08901ca04342b78b7b0ae207c41118c9709c2371c263803f0d0a31f42658aa101aa03ec6b58aab084e1902086c1610809039608680d1011a0434044817501a20a3c0168a9501ca2dbc56d8bc304ca00fc162817703890b1602f815915290a3e56d8bc304ca00fc14782a503890a3e0168a9501ca2dbc1624175821a0344086808900be2b6c1e88d511ae200c408080e50fa62dbc5e182c5051e1d440ba42c5842e28ca153cd511ae1043608681a9011a153c086808d044e04343a78088850b0e1c6e8410d811210141138285011210141a881fb052a2f0c3728c8b01122e6c02f8b7b04e209940e08223083e23cc60e81db1c8e35b423b85d7154231742088459058a069c31c87af021a1e02142c089080a31f40d886ab0bde15cc2af834882970274174839113c504d61538226815b10ec2db4089815a02240f88265007e2f0c26384cb04e215bc2b8813509d6195c3868411070a0d44142836f173a052a09ac0ad011215c426584c718522f0c0f88227011a2c54351813487d715c467a862b0f1a139461c4177954a36b422440fb844600fc6b5820f041203dc28c8c9681ab088c645836b035208f46218176815b035462780d50112) (ReplayFast.packedGroup 6 0xc45b741e3892212344d841c786720de2054c38b1691018640180a90fb612541e081c70ffe018471f8621184219d43fd8c0b17d21fba030c061180e1f1a0e3c0a90fb61254011864903c62a6c3108c210cea1fec60f8c0b0fdd02a640180a90f9e2e8c3f780610a7e37fc1dc81290ff901860e380610fea0ae415e87cf06321fdc618821e838f01f40e3406183ca2f9403087f500fa0c9457b87f90a5a079a0f2cbe501521f3c0f288010072079e3fa832f06321ff43fb85af1c6507963fa80a9158d071e05480608377079c53741738072352a083cd890d4d00d601a88cd077a12e424f8025038e192c3128d9705fa232201ac49d11b623740b9810711ae16741dd847906660c9c18d885b11a623440178b5700de2ad455b823b07aa0e3c19a88cf002600d43d1865e82e707740f681e3103a18cc4604107893a236c08381e516ae235442d84b1063e2342083c49d11b612e408388d30a66146c3b4410791ba0f2c46a853d074a12142aa849d11b61f6c34986250b0a216c0dd8a8f103900ae00080d506660cac173802b020e05cc0948a2a82e701fc0948a3a80570cac19980d5023a0fd40b9807f10a628ac0158a2882e728ec51c8855005712c4015817285cf28f403f8a2c820f243403f89008003035400088ad064e22dc08388b3037f12c41e582e70012002c3504107917a041c1fa8864820f00044568327025222da000c0d5020e000443240e781ce00c4082400180fe228418888bd1ab612441d283d1079e22dc459859d0a7a0f0c34586930cb618941c08001037d0c461ed83dd11660f3c57a847b1b45041e08383a5117a11843108675062222cc1e588b70b3a11c2188c491184103564c98317063e035444d83e109220c440948864862322f42308c2111660f2c083cb910bf103564c9831712f6264c18883e101aa28f42488b5707a20f2c48683b1147103561f080d50252041c46e4395872a2922083c107023a2162083c813037503561f083eb01aa2e441e583f5018e203c01e40d587c2041c06a43f589220ec21f5c3e111b2041e017810687c3264c18d89aa820f0f440548163072a041a1e1c3ab1a590ec66108460874f0ae4741438b80160e2a1d1c0a914690d362f4834c848717cc12142d58b9a0b520d0c1a10d590bf627b82fc856f00fc15b439f85b228c21c4c1d908fe11dc1e381d2831b06341c4439b89be1a121ccc7d90ca50a3615c828c872f06a45624393815210121adc1b1085e35a21a6c58b1a190d1e01f8227056e087a1a2c537007214d219cc50b040901ae016816100d50c5601f862885eb022413a42b7856e0bd405e83850af10bd615b821b01a10ade26e82b71a2e13f417e8578856f086c15b85cd09f6137417a83079a5630f215bc4fb0436137415b82f58bca35ec1588577017a0ce215bc4fb0436137402c8e7f0bca0c1c7298d7b18d612ac4e5858b0f0612f45fe429985fa13f213bca37084909466268de283d32dec52b41c397de00320e0c3a5073d06ee063803c834b0cec63b419380562daa0c7c0bd00b9060633481b3012d05a601c8496828b128c249403d80ae305c01d803d02a104960e08649182a010c0238150816b0cb453240a9816a1fd40c685d3031e17140c085cf056e05140b18169004a332c3e080a90b36200c0928c0d0ff505a64018169016a064a0b4c803016a201c3f7814502c602d43fa802505720adc09287f3184a188433a85570b361d420a2c0b5100e1fd4092802510061fbc3fe83c3184a188419686751002155c10e859f0fe504960ee80590f8d02d62e285cf162a15ca058c05903a9029e2c18195024a10ac0a240738cfe3aba033c5e519c1019601c84f709e604c201cc4cd00ca016401c4065814e13cc05880650a5a149c24c806705ea14b423680a70a4e06ea033c0a709e602c427c80650a5a149c24c803f03860d14039821b00ce0d1c13b8c1a80cf01f43148ab712ea25ac49c898d062a019c3dd86c30e461e943c985e3055e02540f480b480cf019c3c787890d6e06942ed825080cf0a64033407380ca029c27980b10a5a05a4053852d0a4e12640394345814e14b4293849905eb08740b48073869a0d1c0bf818b00e609de262858e82d3193400f81688387029c27980b100ca14b429585270c4e2c9c540817f069a007c0e1821d0c99070e27984f90a5a149c74b83a30ea106ee5b9817f069a10742e384f309f214b424c84c5143a293c3118abf17c2109c4fd406589e60192058c0631511019624c852d00ca189c594843b0a562c9c236803f180e2fbc05385271c2618ac50e82ad0ea221c4358406589e612641718009007e301c01c8b291542029c296852b0a4e293c70986231b0a18ac1ea806513c218a45eb40a7807e14b429581811502063c29380a7069a18a43fc40a7814e13343948038814f13e4296852b03022a040c685cf0a4e2c340dd83e7169632cc1c9827708861fe43fe8a1308be1ea201cc4ab093214b42958527007e2d2c27c84f3007231e413b81d504ca02c417a80a70b1e116c5ae81c28163099424c856d0162070e15b81810c921f1c0e18a810d521c7c56b835a8163157424c862b1b0a15141da858f198a36a40c5868118360e6c52683a707a61ea43d686bd084202c213bc4ab09320b8c59480070fb20bec659818b031a0d143404039857a09dc01c8d850df1))) (q (ReplayFast.packedGroup 6 0x2240fb4201807e03cc6944151954e0444060808d036202f401f80890fca03ec0a883f7152905460d8812b0ec2148446f412b874a143c47d411183620da42e185cd017a00fc4978727011215da07dcd6d191604541cb40b19a820224553406d867a0812031c9d107361a22022c063007e0814022806b807a2f1c60b4045856201147158063040a2b8c266803f00d607ec11b8cd880d701141588bde80c701141588324808b17b402282b113ed011602282b10bda00fc26284c9162a14a4031806d081a15bc50e858f0a5e02c41028b6106960d3c5b3817f031608846b6806b0a8a01c42b48c4881632c54036803f098a1324294840d0b1e287427e8063008a0d445e48367189234442a283d91ada10445d683010dae1b2c36d812b0da101b6031852909920ac42f6803f1c2601b4102821300ba0b5c60a81d5165613fc155820d143a342a036c4c9098a17b470984810a5201140a880b080c714a426484c5056217b401f806300ba03ec0ea840d0ade13f450e858f00da090c10081108487107422585f68403085c56f827480db0ac42f6826f022201b4081411182220882081cb67050e040a07dc03f00c614a458a80450bda08dc5958b5518d203ec1004237824a2f1c60a42018a52131426485ed16ba2e842c7853515d1044615685691571018e29484c9098a01142f6820516c2080408885230aba05440314201808a14a4102818f16c2132426285ed03aa15bc291834f031621420a8c1110a0e138c19f8afb0ac608dc7554111869e277c259407187a6115c038404b8ac63aaa022c03f008a34440258045098a05540a482db09220d0c1fb808e809717b401f80450ae6157c25782db1829011615889bf008a00fc0258bc906ce3422025c2b1137e01142f6803f038e08141b88bdf0686132458a8591009613f420683d907ae163c6b78462809717b40ea8e990096171c27f4045808a003c15881111a8e2f7a088c2b1137e00fc624800f083a17b46a384af05f614c474c811104ea080421c8220808b2d5c15885ed008a054426284c90a521f6425783eb048610142c7846908861a520a8c5ed008a351c024c2b10a61011601f85ed0562012402280410096305420e8151000e075455c85ed007e071c5ef82750ace251429c4591804e3582257c5c70ac212ba284c50916b914e62b18283098a13346538cb505f6003c29c4439898a13242f68b5d0b1e158c20284cd09ca0a1c5278457150a32d434f843882a70e1c1ef81530891160e1028828807700ec1a7457f9ad60ab2291c3eb0b1e148a295c8ed13d2279c1fa89e486031cbc3b5875f06021d92267c56108090c86267899f064226b2267c4cf12ea0c9c4bc44cf864627521ffc8cd11a20c5c46d436f86de2d72155c36f09fd016e155819900b60ffa215c6fd0f761bbc21587a888c705442244201829e080221ac0e9005a186c0a4815501062f2c08a819085b70124007802d02920554295401f8676010400f421989160b6a03bc33b043201dc102846508f90b3e1e78da2851b1254610401f840a007c23184ce848309ac3c941cf8bca26a41068b9d1caa27fa0cdc43507c103ce05e803f17de00340fb821d010a023404582cf1132073c15b80f3095a12645538b1b0a7e076c604804704822e4c0cd857f0bde0a343a84241859e2fbc26a86a31d2d073e01f84ad001a12641208a69039e158c2418dc1002611c468f88490bde18422bfc9530afb35cc5fa457b910a339c5a4456d913e0c7c19883ab141515ae3aa87730eda1acc36786768ad330dc111455988fa1f621cbc111169108f61cb823c8a4b03ac009426784ce1d221d6c559005200b4066409d813a0db400e82e9139a08242928d2685eb0eb442788dc80c3018417a406b80c201aa2b2c0611971156603086048aaf0184636403d80c200f2100c0610401061e030818685230184148408980c20222086c061021912be03084ae82ef01840bb455580c21e5213dc06104f50a1e03082868a8f018439c454580c21b1229fc0610b710536030814c8a7301845b2453780c229421dac061076914d603089d88a5f0184500415180c20542295c06117c5149e0308e808a4b01843d8452380c23472290c0611d3d03ae03080ea82a701840a9439780c20e5a28cc0611c99143e0308cfc8a0f018472044ff80c237e227ec061180913de0308e6689bf018469844dd80c2242226ac0611ced133e030856a896f018455d44b580c2394a258c0611c3d124e0308c8689230184707447d80c22c8a238c06111c511a603089c688bf01844e5445b80c2314a22bc0611b091116030894088630184635442780c21f8a210c06108b5107e0308bb8881f018434d440d80c218aa202c06115a91006030853887ef018453c43eb80c217520c8c0610321085646788d916e2207205cc061176e085204ac1a30a02025405c8d24862b0c5471a439580c20e521f0c34b04090f0e1558d5680230024008405780ae087a1ddc57b04db132c7094011802209b21d0c3a1173d0ec65898039152d0e2e1328576870314340b98d7c8673145c71a433585623342197c70b04090c962858bde856313dc27985ed00720ac218cc09f19dd0c466b8858b0b0e01c2173c1dd00b218c441f403591b200d446e42bd83ba016469742b9830a0cfc207423b8a161a4443341e79a320cf4218820483cb) (q (ReplayFast.packedGroup 6 0x2d7413f8536839f17bc13641c78826361a0dec0bd0af106e620f8a61065e0b120c6c2850855062e11a8c6681570fdc1d18a610199029e0c681b90bb235740c58c4f007e2f0c02c89cf052a0a7c36a874d0ece02ac3bf8889014e0d6c3b041b9989e1daa0c6c03f0ed1062e11689cf052a313c01f876b0ed21a0c36a4183865a21020a9c11d11b5048656d81b881d308140734041984238fa01dc0410075039e4d0862f01ce03a402c808311a612541e081dd04e238fc3108c210cea26645f4847481d323a4073c4670107060c10380e902a604844ce848d1342020c4a38be90d26189451f408381d226744d0899f0306054c090848d01ce0f3c1e88999133614f45e086930d1a18942fe858506fe21e44c0818b107201040f28a910106064a0c5c0e9133a2684090899f0306039c1e8899b079e266429e8bc108a61a4a073c0e7030703a40a98121091e25d20a9c1dd00b224ca090c2f113420ee41d5899b133206fc5468ccb062503a660c897501d2266409089a081d3054c07481830641054e24c803902a60b3c006415382a6060e1e785e082a7126401c815301d2266c4ba83b7189626820a9c1dd1c06077a074c0e9151a18ba074c3cd01d217844ba40e9879a03a416c839f0d12282421a8dd282772bb410c4121804a32f2057c0af172e086208fc2db0ec103ae02f86d31191011e553853e8037298405f80ea803300643b0801b14fe0f2400c801b14fe0b9453e401994fe011c00d811f095a076412c82c7074a0064464411f858e0e9400d8a7f095a047c09d84cb0036011c53f818b02fa07245ed855d0a92048209dc17d0996133416383a514fe006c023818b095a245c08f81c917b612042ae813b0a961f5c66381cf179a1c5400a86c10a5504ee2ae817d008e29fc090c5bf0319047e464817d0306111412c8019905e250c4b280191bd1038e0508b2a8037011c00d8b2b014229fc02380e300360484256811f005a34a4457411f81c6011c0098a7f00362cac105813b0932047c111413b96562e64288813a82432cac0188aa71731047e0168013011e2dea00dc1f303ba29fc417801b023e126c2f082cf12ca0f444ae849512be06f45f68286823f255424783bd12c903664b48967062e25ba00ac01509362fac5508a7c8163179445c40158ae2048408f849b05be0e94171801500122fac5508b15044e088c06c8431081a02c429481c709c235045e4848304e615fc29d815317e2047446e40d98b9223cc05080d90985054e4218de91059048624d82e3000e04842558d47099e2fea090c11f09360b8c00482df02a617942068121117216241854153823e126c16f80b11912071a090c4fd17fe376c3348ce306e5047e08f834b084d047e1cb839b023e126c55088c902a60b7c29688dd05c60e5c63183a5002a002c5f58dbb17fe2f342b182491bd2048440f415389360b7c2968aa1023e0b8c1cb8c63000e2fac58a84ab17f61f641a184830ac213642388405081a17bc464837919160d1c11e8bb107ce054c6e881211041047e08f83ad0697126c171839718c614b40048b150bca15bc20684f7080a117c2c6858b09561e0c1a58c46875b047c1cb839b979e12a4689411f823a126c171839705be14b41d2800b17d62c542138dbb11c20e6c5e6856304920eb46f5811f12c90eb608f884487372fac16f8379040a322c63e85650a2a3744224811f10990e5e24d82df0a5a11fc240855d0cce161c25a80b1038e2f3420c85a287170de41b98bcd0bde26a42b1840686e301640f7886b03ba21d4603887f11060aac42d84bf0cf613042fd8e0110f50cd61f5827f08b50cbe0d48df485eb2f44618877b081108d6674810f821e1ae2109cc3507e105c624c81fc812300bc0488bef0975053634f81f68207162c25e40a18a1a17b419a8039099235f402280a11c2614241b840a1866a1314266850d081a040c050826f046a13940a64103866a14342b7828309fa00e46be80450f960cd4286840d020600e46be803f1792053427289a90425053619a84c509921434206858f175a00e46be85ed076a0cba081c50d0bda0cd41c5840d098a1334081823509ca293c22b84fd0992163c0a680a1045a111c02f82f50ec1053619a838b099a09d4081c38b066a1314264850d081a163c2b7828309fa2eb401c8d7d099a17b40b8820b0872040c2a9822f0a6a0e5c02f814d15720f821cbca2115d105c619a803902e235f21c5c3710713158c74c4371866a132426284cd0a1a08d42df820d1cb904561f383e3022a1f621a0c86111f20cc4487433f87962e4219ec1dd0c660af2008c0110fc105c6022822282db09942f6869d099a2d4c134408383522df4041817101fe05b2192c97d14e625ca180c2b716350b6e07c86d48557008c71f8c270c4211cc33a87de850f0ebc622424387120af20a8c151018202f46778151072600fc14384a71a5202741028341048605443f580b10b9a02f4045808515521c6c567822b1a660ffa143c23704870274102851702a200fc121862d0182032405884a70b9a02f4046808b010a0e4c73087970112057c3f283e9001e0ff430842438b9a170c1c54151817a02c404e84a7007e2a9c0448d29040a0cf44e8411180be06a41d640b1817a00fc058409d817a00fc05881b106d2170c01f8111011a05441b682370e4e02742354237817a) (ReplayFast.packedGroup 6 0x238460481d702960bec6458da6829736dc5fe814b0e35055e0d88d69014e00fc2aa84ee82970c542c140db81b6052a0a6c2a5154904ce15482d2816b06145b6406b97ea254a02bc729029900f605a8a10807704cc01d80bd00d500ee01d8133017a301c02e82c30446073c27389d08077055c0fa8aa70266055c0fa8499007613d42f48e128077015c099815703ea00f424c8c07017a23846048bcd11ea00ec0bf834f06e6193201dcbcd11ea27742f78d6916660dcc01d834f07522e9c0bb844b0a4e0ae202bc13302ae07d416b803d0932301c05e843f035a345c3338bd518120ea426c821f086635a45e489dd052a05940e0856a807b015c09980bd035a00f46b44057843602f460a805682af301c0068246826702f4360815701cd02d605a8324805b284c0b48761005a0564099810082d30f141ec876081ff06a40468ba500b231f4677816b01fe2f2a0b1c55d0a9904262f6816902120c540734135899a31e409a41618ade0a0a0aac03f0cce238424e8dbb05c609445574149807e1d6a093c76d0db21dbc3b985810bb6049a082c6190e7503f64fc888b13fa0c344f940b18d8e02c421687228163041438486c708521c64363841108361c742c580b1089e05d407e838d0abe344a082c4230d8d03f618384f6814708142b2844c811f07741214087811a021c0228163178e0de2043c16102c605240aa802d109604145be81ab010e02340478275092e06840db8190811f05840aa8163020a2df40a480a3081e023a051c10501fa021e04384cd01ce212c0e240878356039c016816102aa058c0828b7d1096052413a808714d20644051831481fb03f40fd41b7810e29a20d5c161035504160168bf7020a1f444258610836b0ac402285328343028c01441878d82039a0bac43b1af20f4c1ea8015040e0a9a0afc5951c85055e05e8378828b13e420b4135899a08ea04ac3550129031607680c482430e941bd41038bd60a82071c4fb0a7d037e2f7839881a700b40c340d185f2096c19a40c587be39cc6b740019176000437640bf885a13c42de8b34815f2e6c00581e8815318c4383408386f2039a013c4af0ae5006e04280590036099401380530026031405f88850036008e132857c80370164041806f036a02fc02980c5003602a425880228153107c5a4401b818a006a011c083036a01bc02c81bd03de1f840638385017a00fc0ee80af01ce078c06980a9118624fc49a893b0046141428d82ef0c3a0a6c06889368153078c01380df1256230448d892700461414177861d1246196c19180a91b1a248206fc1e30946038c28280df0c3a25244a784ed12a1038e46d8323119a00d454140df894601bc282861d0cb6038c4d385410c1a134418583f301be0e941d98b9112f9038e011851b0289034e0f189b1127a24a44a689a511b206dc26985410c3a129432d898701520e945c88d5e81a3196c05440af842e2e3a054cbf901be0f6c1f98e71181d015e10e80568107305c02c802700a6031c05785130bea020c05482e08107031c05e808312f626741868992815f020c05e80af01a62582057c0c719f602f401f802705c2267471a8db107ca0f2c19b4083982e020c05780d101a60c344aa40d3818e00fc0e18a3081a3031c07340af815e016406881ef12b1034602c803f097207e40e18994815f031c0418b2101cd020e05784b9010502be05780c719f6031c09080e6815f30546524083950611dc63b8193018e362a031c229165500e624580ae80530ddc031400b805200c400582b10019002e018802d044e088c01c800b041a020c3bb85f101c6033a041c00b014200b41118209007200a4113800701a6033c1b5826f026a0b2c5aa8b9d06e6156c031ca5301cd002e014800701a215c4016822704460024479843102be08d4206856f01a6002c10c803100be020c1e6854d149e018a068c0d3007200b411181ff0052089c00380d1053e09bc139813503a60af40ba40d3805a089c01880e281a300b401480391c1200c424f813100620994016808308221a241a88dbe810700c40168c5c807300b41118031005200e410685e50eee27440048dd50206103201cc227054a1e62014c0d10052020c0fb802d0072002c0048d6b048a35240e481e481a3020c0168039044603442e685c309c20eea068c029010607dc01680390446034c106820901a207f411380310996395415680e382ca3172069c0d10052020c0fe81f7095a12e43e1802d0072089c14a800703b637042b18c8b179a068436087530ed2034c39740d18052020c0fe81f7095a001c06881df03b5034601680390052020c0fe8223041a17c41364083805a00e41118029000e1c1c5dd88250aa22d540ef802d007200c451b88ae808f038c0ea40398472011c01c8d290abe2f340238029047200e471384991c0620943908d2b09720024003871f01a2020c363813307dd03461b28358810713ac28f86870ce2108c2ef4047847200a40fb84ad0932011c01487c3047207dc44c84ad093200b40038d1717aa087c06881db118a0e2c281808281a300a424c87c31a2a3024018802d000e158c5e6823d01a2322c2a78bff02ae2fec4e4881a847b00a424c87c303ee22645ea800707161b04041423980522eec0fe8706846b1384272840c845b08e412a8190843335240f2c4811c0d077e2f882d113b6)))) (q (q (ReplayFast.packedGroup 6 0x640d880a706d2003c013809d081a09d46538ba1014a0a242ac40279b32003e0d88d690032029c002806b004e0274206856f07f637b4559800f01da2cac131806080d7029c277806b06b6001c00b8369007e327400a830513a101ae3b081b1002e00140358099019901ae003801706d200fc0138c9d002a0c24305856d1435009e05384ee8033005c0d88005125d005e0378017014e021404580191d16135200cc005007e005c0558369036201bc003809d0ae210342b78085011601ac07d801501820234013846b0fca327420180190442043426e8cc902f1006614580750b320ba400c8e5480d732742ac8db506da398c08a83b5098603c403540ab807e001405f80ab011a01f405380b91bb6080c375842f115102e601f8005017202fc04686f1072a02f43d540bf811a1b541c9806f0186376c0028007014e02fc3c984f102a6210205fc0c31bb606541b48351018a1e9414e80be818b01bc0618ddb032a09941a8803f0a021dfc31f40c3800a02e41ca80bd0ec102ae00280b900de099400b80a706d20d4401f872101561ad402d8ddb0d8e0e5438c80bd81f2085205cc369002e0db415e870681571c4438b819f1bc101be00b80a706d20d4403784eb011a02ac181803f0e421c4436387170a0228dc56840ab80de005c0d8803f0aaa35a2037c01700de12e4181870680df01bc05580d5136102ae037801513d6005c04e85ef014e217c134406f8bde005c0538369007e1fac037888d06122d7464e826912c1005e0028089002d01ae03a8220802f00140fe80bd01e612b41b4809d000a115404680c10362029c06180170442031423c80b9015601aa062c08b010a30e41d081cb0a42034c3b04017895a02340d882ad042e2d4408585a7159213a400b84b4818703040d880bd01e612b41b4809d0116021459d8e61027a2b240af81ce817b00140fb40b98bde30a2055c2610af5006e046801a80ab0d5c5c34005817a031c002857900a7001c1114027874a155c5074005804e0adc02c8053018e030c06580bd1aa22f0c1a382950172031400280ab098204a403c840b038d001605c8b9100b22f0c01382b700a6015406380c3019600140dc83d4800b031c02c80bd0af20d1c06180cb04e209ec14a80b9018a2e441d2805505c611dc5e18027056e077419f80e1034a050c0a08485006a183c00240e181720cfc0638347052a03146db8762818b2e4406583691ad20d6c21e8027007e222205cc0c700b202f406180cb1786009c15b849f018a02e409885ef1b3212047048aa302561d82062c059056e014c06380c3019602ac03c89d08173081402c80bd0af209c408c8c8517863544013805300aa031c06180cb017204bc2d08565065e065c5fe80c50a420f5c1ef84de818b031430140b9868e0adc16282ad0026107c29089d11b5e12f2013c0c30196016c02c84b100a6015405c820b0026107c22080cb0186016402a80530172082c009841f00b6031c25880bd172219a41ea8347033616b401340b981c230c40658059018e0adc02a80bd13a20b8c5c884790cd202e410282d51879038602c805300aa030c0658139029a083c29240d3802602ac20f88fa812b0ab4035c75100d501ce297886280cb001c0fe405191ae0cb4466404780161002016c007044100a60ce8064803b006400b81f11656003c579828f01fa126c23d81991736329c0e081788033011c01481d1002e006424d84991352088c264801d040a00b4206833901cd007624c834d002e00a40f88019008e088c00e81d104ae0a3c24d847b005a10346b88c89191a04840bc402d8b92169c634802c808f005c0148257003208c426e849b093206640b4805f001604043e983108053006400b81f1055209d200bc01905521214028801703ba13340f980e100e6085c00e89a9105e255c3a987690ebe025454c401780e6005c0cc8e0d007e30540234017803212642f280e100e6085c01485a7154e2d7400b4029935230fc58d80b3005101ce24c849b115e014646380190552132c13440198996006407f8499044e16dc1108199152611e407e8c39045e12ec2d984ad14fe01440ec807301a6312408184650e6e0de2081c5b3045a040c09f858b1c5d034e24c8227093603245a4841f0a422ba2039c0d31a21006624c80fd0b662e340cc801900e6313c56f818680e712642d9849b08f238bc2c5829700e501465d9812515ba018200cc47901fa1264113822118720514028849b18c2006432885ff04d20ad200cc25f146e00620a2c0fd049a03fe24c8051179d03f624c82a50311038623d84ad0bca132c5958af304ba003c125858d054a1e8205dc52d0a52179c266836f014213f40c78af303a901ce0398ab501f902ce57f8bcc812f017c65d88c880cb024c059400d8af2001e00684f3000e133440c400d801a025c1398006801b001c0708088800f03fc0a58065000e06040a24007829617bc07f806505fa003414c82e309b21efc0038097096e06cc236855b06a22e7405d415583da2362032c06502970ac407f837901ce0c5407f86c106a2142c0b940ff807e00340ab81c301fe06bc01f8205002a32145fe83531b7503fe0a582fd007e003417180071652055c05382b704ca007428e8c790fe230f40aa835101fe0af4212414b85fa00fc00682e3000e055c0e1805919b61554642830106a6) (q (ReplayFast.packedGroup 6 0x246ce405d8012305202ac0091891014e00486bc809f0024361403f80120dca005c375001300fc005876906be0022008c011182d012e0088192807b17b415887e715ca2c440254029899a108401e40138052004c13782d6805300a41328013083a289c48e829f0e9a1dac00486b10daa2d143b34029802609bc501800900ba02a441740138ea600a43b382bf0012013c352838904ca280c073836700a6015400986070c761a8c16040138012004c083868f0dd1015602980e706ce0afc004804f0d4a0e241328a030daa0154160863d0c12004e00980b680ab0ac414a8189052d013e501802900aa1c7c00486bf009e0e24132805b0f762f7404980a10e7901561c4826500a610fc02a85dd0ed501560738367140600240548b1d0ebd014e00486b08027004c0278716805300a402980e6805301542b1802904ca05b43f340298012178c6fd802880ab00242f1802908ba0afc501827704d637ea014c0290d85014e15880bb114900a60d182bf14061c8c12082c90c7a182401f805501ce17b4158805300c21bcc0408029152e1cfa030c5ed164d0156501872303460afc01f83510482013c1648b1d0c7a1e943048367016e01543d98c590de61edc2b08387176a10dc19d8c5e80ab1eec61180538d860d843dd404785622f4a020c6c10105001600283788037099c3aa4011803600140de80070d120c4c02c801b037a001c029807914c207bc1a38005199a065c00884bd172229ec6b5838f05ea382c07a403d862a03a2013c235149d008e1e58a4a8027020402a400f892a0102005c00515b500260738005801e0014004808d07261102004c013004e00f42b7800f115e009c2b18022800b009c2e080a7000a00242b782cc8013009c2e6800901160304064841f00160e842b085430a1e0234023800f000a15842b183fd0a8d002e01385430012032406085610a1e17342e084930ac6023402380a7001e09d4134864f00c9002600580a7002600140048c43019d0026004803d800a009c053856300c215e2004c0270b8e170400480050ac615842b7803d1d56315a01ec0270ac62a7c2b7800518fa150c00580a71b8e03dc0378094804f00140138075001200f4208800b014e0d4435187050ecd00f60138013001e3172013c06700e6120406480c10016023400480a7007a0ab410b8479078e16541d38b4900f601ac0238013001e0d44036802702bd01b617f83d9078a049a033c06d0016023400480a7007a0ab410b80c1019201cc2408479078e16541d38b4900f601ac6e88047010a022c1278a6909aa09f44de80670a32252a03dc0a700160ab40048005089219ac09e829101de11f46744073807a085c053800b011a0ab406080c9008e003c004800500e61124226866b027a135403d854901dd01ce01e8217014e002c04682ad00d62ad4033406d814e0014030406b800a04f42cb84d500f60a0201ec06b01820234064804700da00f446580051062046c4a9403d80da02340058013001e002401e808d014e002c3a88005027a208c6d684d50d7607dc4128dee80db0234042808b0016029c009800f001200140308a6909aa01b43a8813d007b112455a803c80db02340058009061e030404680c9008e022c04280a7000a018453484d50246099400486e500fa002c009800f06a200fc03681490eb21e7c159866d0c2a30b437384f115fa2812036c08d014e0024372807d0016004c1a8803f034e1de4680863d0c2e051c38184f112dd01ae046800b014e004c007822109ce08443a880d880cf004c007803c80cb004c00789ea8017002c13288c70046002e0538013001e0024002835100d6002c02d805f00ce0a5404480610ac617940328d710b160aec0d386d3122a23f41a4833100e5019614a805f014e00241a8841109ba069c03686d300c9019e02d800b00260024033400b80260f0c00580a70ea5002e035800b00260a542db841106a20aba005c06b001e0d440d3841107b205640058100811303ac0d38411122101ee089810e80d700243b340658026003c1ff4033907a060c419401381122f0c0448007000a019424c815100f60adc0078009007e03cc11b8347098e31f403780e3055a3024545829300d6347c05780d1006615242e0801318b60922044c06502a20c04053803f0932380c6948e27000a001c275835103160e4437a406580ca1c1c003830280cb0014032407b800e15e403d84c70112001c0028171001e002401f820101c6322c63e8c090146206a044c007004d01ee0038d73056e13ac004800506a200fc102809f1352044467786e5146e232404b80eb0dfe041203ac1a90012153a037c1a9001200142a7406b9c5201ea013c151193500664da89b10556236a007c00f014e001c1328009040a00540028089190a354413a8e2f0ac6009c15e801704aa0c6403584590f6600641f6406b950a27240c688a8804f003c00280890e0d00660048351007e13c46c887b8802f23c44d8400f802a15e2004c0a7001e00240138bcc801300640048207001e001457340098012003c00b841480130064007801706d21f34481800914ea21bc21783f90cba1d8200cc00f002e0da400284d70136037c00c88af105e255c00a85ca8033005c1b4800509ae026c64585ef014e00640078b0313a200542ba81fd160d009e2b18bf4801f003c0028088801f) (ReplayFast.packedGroup 5 0xb4495801712c6016416181dd1362128c09d4017802600b449583bd004a002c00b8840805b0ef4009800b1082046401b8c4a802f00e400b400b805a0064005800d0af1002e005802d1362220401e89ad063a0ca44ca80e700fe0a8a01ec0190252002a016c00b1832006646d8019023a210200cc8db00b200b40ee8018805b07d46038963005a25f201bc03b0ded00b600981eb002d009e603833c802f00ec4d8400b92fa002c46d8d331369002e4da897d18ea0ef4321864b0c8e19142fd865b0c4a198c2fe838312c6003434489d118ba005c4d3853d001626c403b8989006e0f74176837d0a320baa00bc2790445002e00981bb1b7a24ac4c48b0b06760f6c72c800a8027004c02387008027004c00b82b1004e005418940278562005c4e88013805a00f450180a1004e04d457983510025009e013803f03a900b601f803d004e280c6ba802d104e379c38d402d805a00fe01e850b007e17b4024403f807a142c00b82b102c202845c1403d94f6005c1588222805b280c01e4017802e009e5018058802f011400b846d0211005e01f8011004e005c01f40278be62a040bd803f036a280c1588381005a0d1425d802719e63aa467a403f808a07542f68a03076200f45a98af280670204278804e803b371c13a801d002a01c2002c5e511f607041df8c410a6a04dc6588004803b008c15285e5076a007408b4023800e397c2c3858905ee008c05680088047001c72f8d5100b6017c5108224801b021c03340078046003400389dd05622f342af8d2900ae00ec0fb84991af6136c2ae8e690ac617bc55385bf0ce6101c021834f00ca00fc073402991f6006a011c2b10011005e00381b5099201144df8d4f0051004600b801102ce2f1c00440178022005c0038167008a0c8200bcb15002e06d400440178022056c0a781671792274a008c067002e00440198b15150600d40ee80228067005c033801103ba283c247804c8047047442182ab107d005e383801700b2019c10b805500ba00cc03980510082207432a802302a9014670d822b0047008c028404180d2118430e80d70082008c028828d124e078441d4051893600bc59587e918d211442e4816280830af4047824f04a6036a019c06700b2283c4348a0f023a1d14466401780b2019c10b805d008200cc030800700a207b40f08063002e236a031c0d5002a039c19381cc80a335544204017936a24fc00b89951256018c6084033800e00ca020c0b100ce016446b811d107900ce0198041136a25f469988da80830474028400980120102039c0091b7101be004809080db0024173406b801208ca033c0091a2101960048d6480c3))) (q (ReplayFast.packedGroup 4 0xcac18f80e7001207b454786210c3e19d42fe837f003e06fc03f8983131614f41d5846f09e2122200fc11d02522342004c0210656039c18f80010006003400c8009004a0cfc0df883680130cac073831f00060004004801f07ea00ac41b807f106900ae5f581290069007e421898b003e265a004c0130002000c006801905ba210c5c88beb001204a43b483a5087600d401980dc804b20ec4c7802700fe29744c14019800621fc03685850c3a196c000802b01aa06fc4d289b307ea0eac46c8c2b00620f445c5894c8007004c000803b18260054073832b162a205c08e885a8003000400a80e706560c9c58a887c80030034001887d064e039c18d887700fe21d427580010af20dc45b88816800713ac195833301ce361c4d5807f0032009446b8003079e2e441ae40258666047441e8027055500362bc8013005e002417082e3001a004423c847b00de10f40ae8a15035a2a8c1ea806b032204b42e18b8105e602d2001c00306660cac6c389a31356039c03f82dd130900664418333135d005e00380028017004c00440038016210400b897d0006012c4c440038026002c420801712fa301c4d889b50032128401283a5079e269c29e800308ba0022001c3dd04260fc40018c8f0cc1009600b897d00162e444204017936a00940058841077a) (q (ReplayFast.packedGroup 3 0x54011856f002213740f3823e801b001400688c902662c3c00d4005801a10fc08f40019bca3664642800d0ec2003c001800d06a20004002400f8046001c0598011001d0036003843b0bd216c42c385890b6e0aa461f8aff1172000c235817d179a00741534003800217a46bc843f00be36ac236800700060154011801113ba15dc1ce856300521e5a001c05f000622c407283bf077a0f04195885c8007003402f811f0006014a007c00118b900160098004801b004c3d5400980261dfa001c3630681000600b80010006002400688830032205c013833f0056003c43d4019823a04a442d40098002000c0068019090e) (ReplayFast.packedGroup 1 0x580010012005a000c003001e11940b78003000200545078003001e001c0008005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21010 : (runProg 6 (evenMask 217) (s21010,get4 s21010 0) p21010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h122 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5542 u26 26) u36 36) u90 90) u100 100) u102 102)
  have good : Claims4 f s21010 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6394 u24 24) u88 88),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,Z7716,Z1037,Z1037⟩,Z2330,Z3352⟩,⟨⟨(R u38 Z262 38),(R (R Z6957 u24 24) u88 88),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1482,(R u113 Z2534 113),Z3826⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7142,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u38 Z1873 38),(R u63 Z2814 63),Z5186⟩,⟨⟨(R u79 Z745 79),(R (R Z7532 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2107 u33 33),(R u63 Z3127 63),(R (R Z5613 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6744,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z7764,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,(R u38 Z2362 38),Z3493⟩,⟨⟨(R u79 Z340 79),Z7006,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1530,(R u49 Z2597 49),Z3879⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z7310 u24 24) u88 88),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R u38 Z1935 38),(R Z2883 u24 24),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R Z7551 u24 24) u88 88) u122 122),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,(R Z2134 u97 97),Z3201,(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6804 u24 24) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1277,(R Z7839 u122 122),Z1277,Z1277⟩,Z2393,Z3620⟩,⟨⟨Z383,(R (R Z7054 u24 24) u88 88),Z383,Z383⟩,(R Z1627 u24 24),(R (R Z2672 u36 36) u60 60),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z671,(R (R (R Z7410 u24 24) u88 88) u122 122),Z671,Z671⟩,Z2009,(R u49 Z2932 49),Z5481⟩,⟨⟨Z917,Z7608,Z917,Z917⟩,(R u44 Z2152 44),(R u127 Z3249 127),Z5843⟩⟩,⟨⟨⟨Z194,Z6894,Z194,Z194⟩,Z1392,Z2478,Z3725⟩,⟨⟨Z429,Z7099,Z429,Z429⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),(R u113 Z2739 113),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨Z714,(R (R Z7509 u24 24) u88 88),Z714,Z714⟩,(R u38 Z2045 38),(R u127 (R u124 Z3050 124) 127),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u18 Z973 18),Z7660,(R u18 Z973 18),(R u18 Z973 18)⟩,Z2235,(R u63 Z3273 63),Z6119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6622,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1051 86),Z7741,(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2343,Z3397⟩,⟨⟨Z284,Z6980,Z284,Z284⟩,Z1492,(R u49 Z2543 49),Z3832⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z7150,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R (R Z1920 u97 97) u102 102),(R u127 Z2837 127),(R (R Z5231 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R (R Z7537 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2112,(R u127 Z3152 127),(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6772,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z7784,Z1129,Z1129⟩,(R u38 Z2366 38),Z3536⟩,⟨⟨(R u79 Z346 79),(R Z7015 u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u86 Z1541 86),(R u113 Z2622 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u15 Z630 15),(R (R Z7317 u24 24) u88 88),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u38 Z1939 38),Z2891,Z5307⟩,⟨⟨(R u79 Z786 79),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u44 Z2138 44),Z3217,(R (R Z5770 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6812,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1285 u81 81) u90 90),(R Z2398 u102 102),Z3639⟩,⟨⟨Z394,(R (R Z7083 u24 24) u88 88),Z394,Z394⟩,(R Z1631 u24 24),(R u124 Z2684 124),Z5066⟩,⟨⟨Z702,(R (R Z7495 u24 24) u88 88),Z702,Z702⟩,Z2025,(R u113 Z2956 113),(R (R Z5514 u26 26) u90 90)⟩,⟨⟨Z948,(R Z7617 u122 122),Z948,Z948⟩,Z2156,(R u127 Z3254 127),Z5986⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6900 u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u12 Z1402 12),(R Z2502 u108 108),Z3739⟩,⟨⟨(R u65 Z441 65),(R Z7106 u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1785,Z2750,(R (R Z5149 u36 36) u100 100)⟩,⟨⟨Z718,(R (R Z7514 u24 24) u88 88),Z718,Z718⟩,Z2065,(R u127 Z3061 127),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u18 Z984 18),(R Z7672 u122 122),(R u18 Z984 18),(R u18 Z984 18)⟩,(R Z2240 u108 108),(R u127 Z3293 127),(R (R Z6238 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6670 u122 122),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1058 86),(R Z7747 u122 122),(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2348,Z3418⟩,⟨⟨(R Z295 u102 102),Z6990,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1497,(R u49 (R u18 Z2548 18) 49),Z3848⟩,⟨⟨(R u79 Z551 79),(R Z7157 u122 122),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u38 Z1927 38),(R u127 Z2847 127),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R Z7542 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2119,(R u127 Z3163 127),(R (R Z5714 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6795 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,Z7801,Z1168,Z1168⟩,Z2377,Z3595⟩,⟨⟨Z366,(R Z7021 u122 122),Z366,Z366⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2633 113),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z647 79),Z7380,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1943 38),(R Z2907 u88 88),(R (R Z5424 u26 26) u90 90)⟩,⟨⟨(R u79 Z793 79),(R (R Z7564 u24 24) u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2144,(R Z3224 u122 122),(R (R Z5776 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6835,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1366,(R u63 (R u15 Z2417 15) 63),Z3647⟩,⟨⟨(R Z402 u88 88),(R (R Z7087 u24 24) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1654 u88 88),Z2700,(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z706,(R (R (R Z7500 u24 24) u88 88) u122 122),Z706,Z706⟩,Z2030,(R (R Z2987 u26 26) u60 60),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨Z960,Z7627,Z960,Z960⟩,Z2180,(R u127 Z3260 127),Z6050⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6948 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u124 Z1429 124),(R u49 Z2511 49),Z3762⟩,⟨⟨(R u65 Z450 65),(R Z7117 u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1789 u33 33) u36 36),(R u38 Z2767 38),(R (R Z5154 u36 36) u100 100)⟩,⟨⟨Z722,(R (R (R Z7521 u24 24) u88 88) u122 122),Z722,Z722⟩,(R (R Z2078 u100 100) u102 102),(R u124 Z3115 124),(R (R Z5569 u26 26) u90 90)⟩,⟨⟨Z1005,Z7693,Z1005,Z1005⟩,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R u127 (R u124 Z3297 124) 127),(R (R Z6354 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6723,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1111 86),Z7755,(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R u38 Z2356 38),Z3458⟩,⟨⟨(R u79 Z328 79),Z6997,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1504,(R u113 Z2568 113),Z3868⟩,⟨⟨(R Z562 u76 76),(R Z7172 u122 122),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u38 Z1931 38),Z2855,(R (R Z5270 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R Z7546 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2128,Z3175,Z5733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6799 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1180 u88 88),Z7820,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2384,Z3616⟩,⟨⟨(R Z377 u24 24),Z7032,(R Z377 u24 24),(R Z377 u24 24)⟩,(R u127 (R u79 Z1595 79) 127),Z2647,Z4855⟩,⟨⟨(R u79 Z658 79),(R (R Z7404 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2001,(R Z2911 u88 88),Z5457⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z7601,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,(R u44 Z2148 44),(R Z3229 u122 122),(R (R Z5783 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6882 u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1381,(R u127 (R u79 Z2446 79) 127),Z3686⟩,⟨⟨Z406,(R (R Z7092 u24 24) u88 88),Z406,Z406⟩,Z1712,(R u113 Z2731 113),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨Z710,(R (R Z7504 u24 24) u88 88),Z710,Z710⟩,Z2038,(R (R Z2991 u26 26) u60 60),(R (R Z5538 u26 26) u90 90)⟩,⟨⟨(R Z967 u81 81),Z7645,(R Z967 u81 81),(R Z967 u81 81)⟩,(R (R Z2188 u108 108) u122 122),(R u63 Z3266 63),Z6110⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6952 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1471,(R u113 Z2526 113),Z3774⟩,⟨⟨(R u12 Z472 12),Z7130,(R u12 Z472 12),(R u12 Z472 12)⟩,(R (R Z1814 u97 97) u100 100),(R u86 Z2794 86),Z5174⟩,⟨⟨(R u15 Z741 15),(R (R Z7527 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2082 u100 100) u102 102),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R (R Z5581 u26 26) u90 90)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z7705,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2326,Z3317,(R (R Z6374 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,Z7727,Z1038,Z1038⟩,Z2331,Z3357⟩,⟨⟨Z275,(R (R (R Z6958 u24 24) u88 88) u122 122),Z275,Z275⟩,Z1483,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3829⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z7143,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z1913,(R u63 Z2815 63),Z5189⟩,⟨⟨(R u79 Z747 79),(R (R Z7533 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2108 u33 33),(R u63 Z3128 63),Z5656⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z6747 u122 122),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z7765 u122 122),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u38 Z2363 38),Z3495⟩,⟨⟨(R u79 Z341 79),Z7009,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u86 Z1534 86),(R u49 Z2598 49),Z3881⟩,⟨⟨Z618,(R (R Z7311 u24 24) u88 88),Z618,Z618⟩,(R u38 Z1936 38),(R Z2884 u24 24),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z7553 u24 24) u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2135 u97 97),Z3211,(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1280,(R Z7842 u122 122),Z1280,Z1280⟩,(R Z2395 u102 102),Z3632⟩,⟨⟨Z386,(R (R Z7068 u24 24) u88 88),Z386,Z386⟩,(R Z1628 u24 24),(R (R Z2673 u36 36) u60 60),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨Z689,(R (R Z7489 u24 24) u88 88),Z689,Z689⟩,Z2010,(R u113 Z2952 113),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨Z922,(R Z7611 u122 122),Z922,Z922⟩,Z2153,(R u127 Z3250 127),Z5849⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6897,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1393,Z2494,Z3729⟩,⟨⟨(R u65 Z434 65),Z7100,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),(R u113 Z2743 113),Z5141⟩,⟨⟨Z715,(R (R Z7510 u24 24) u88 88),Z715,Z715⟩,(R u38 Z2046 38),(R u127 (R u124 Z3051 124) 127),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u18 Z974 18),Z7665,(R u18 Z974 18),(R u18 Z974 18)⟩,(R Z2236 u108 108),(R u63 Z3274 63),Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6630,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1052 86),Z7742,(R u86 Z1052 86),(R u86 Z1052 86)⟩,Z2344,Z3399⟩,⟨⟨(R u86 Z285 86),Z6982,(R u86 Z285 86),(R u86 Z285 86)⟩,Z1493,(R u49 Z2544 49),Z3842⟩,⟨⟨(R u15 Z525 15),(R Z7151 u122 122),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1922 u97 97) u102 102),(R u127 Z2840 127),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2113,(R u127 Z3153 127),(R (R Z5710 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),Z7791,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2367,Z3553⟩,⟨⟨Z353,Z7018,Z353,Z353⟩,(R u86 Z1546 86),(R u113 Z2623 113),Z4777⟩,⟨⟨(R u15 Z634 15),(R (R Z7318 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1940 38),Z2896,(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),(R (R Z7561 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u44 Z2139 44),Z3218,(R (R Z5771 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6814,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1286 u81 81) u90 90),(R Z2399 u102 102),Z3641⟩,⟨⟨Z397,(R (R Z7084 u24 24) u88 88),Z397,Z397⟩,Z1644,(R u124 Z2688 124),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨Z703,(R (R Z7497 u24 24) u88 88),Z703,Z703⟩,Z2027,(R u113 Z2958 113),(R (R Z5517 u26 26) u90 90)⟩,⟨⟨Z949,Z7619,Z949,Z949⟩,Z2167,(R u127 Z3256 127),Z6030⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6918 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u12 Z1411 12),(R Z2503 u108 108),Z3756⟩,⟨⟨(R u65 Z446 65),Z7108,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1786 u33 33) u36 36),Z2753,(R (R Z5150 u36 36) u100 100)⟩,⟨⟨Z719,(R (R Z7515 u24 24) u88 88),Z719,Z719⟩,Z2066,(R u127 Z3062 127),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u18 Z985 18),(R Z7677 u122 122),(R u18 Z985 18),(R u18 Z985 18)⟩,(R u44 (R u12 Z2246 12) 44),(R u127 Z3294 127),Z6298⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6706 u122 122),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z1059 86),Z7750,(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u38 Z2350 38),Z3451⟩,⟨⟨(R u15 Z308 15),Z6993,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1499,(R u49 Z2549 49),Z3849⟩,⟨⟨(R u79 Z555 79),Z7159,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u38 Z1928 38),(R u127 Z2849 127),Z5261⟩,⟨⟨Z758,(R (R Z7543 u24 24) u88 88),Z758,Z758⟩,Z2121,(R u127 Z3164 127),(R (R Z5716 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z6796 u24 24) u88 88),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1176 u88 88),(R Z7807 u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2378,Z3613⟩,⟨⟨(R Z374 u24 24),Z7024,(R Z374 u24 24),(R Z374 u24 24)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2634 113),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R u79 Z648 79),(R Z7387 u122 122),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1944 38),(R Z2908 u88 88),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2145,(R Z3225 u122 122),(R (R Z5778 u36 36) u100 100)⟩⟩,⟨⟨⟨Z173,Z6853,Z173,Z173⟩,Z1369,(R u63 (R u15 Z2421 15) 63),Z3651⟩,⟨⟨(R Z403 u88 88),(R (R Z7088 u24 24) u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1655,(R u49 Z2707 49),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨Z707,(R (R Z7501 u24 24) u88 88),Z707,Z707⟩,(R u38 Z2032 38),(R (R Z2988 u26 26) u60 60),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R Z964 u81 81),(R Z7629 u122 122),(R Z964 u81 81),(R Z964 u81 81)⟩,(R (R Z2183 u108 108) u122 122),(R u127 Z3261 127),Z6062⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6949 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u124 Z1438 124),(R u49 Z2515 49),Z3763⟩,⟨⟨(R u65 Z452 65),Z7118,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1809,(R u86 Z2783 86),(R (R Z5156 u36 36) u100 100)⟩,⟨⟨Z723,(R (R Z7523 u24 24) u88 88),Z723,Z723⟩,(R (R Z2079 u100 100) u102 102),(R u124 (R (R Z3118 u108 108) u122 122) 124),(R (R Z5571 u26 26) u90 90)⟩,⟨⟨Z1006,Z7695,Z1006,Z1006⟩,Z2295,(R u127 Z3298 127),(R (R Z6358 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6728,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u86 Z1112 86),Z7757,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u38 Z2357 38),Z3462⟩,⟨⟨(R u79 Z331 79),Z6998,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1510,(R u113 Z2570 113),Z3874⟩,⟨⟨(R u12 Z579 12),(R (R Z7307 u24 24) u88 88),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u38 Z1932 38),Z2871,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R (R Z7548 u24 24) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2130 u97 97),Z3177,Z5734⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6800 u24 24) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1248,Z7827,Z1248,Z1248⟩,Z2386,Z3617⟩,⟨⟨(R Z378 u24 24),Z7034,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z2668 u36 36) u60 60),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),(R (R Z7405 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2004,Z2912,(R (R Z5466 u36 36) u100 100)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z7604 u122 122),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,(R u44 Z2149 44),(R u63 Z3234 63),(R (R Z5785 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z6887 u24 24) u88 88),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1382,(R u127 (R u79 Z2447 79) 127),Z3697⟩,⟨⟨(R u1 Z414 1),(R (R Z7093 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1736 u33 33) u36 36),(R u113 Z2732 113),(R (R Z5110 u26 26) u90 90)⟩,⟨⟨Z711,(R (R Z7505 u24 24) u88 88),Z711,Z711⟩,Z2039,(R u63 Z3037 63),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨(R Z969 u81 81),Z7646,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2189,(R u63 Z3267 63),(R (R Z6114 u24 24) u88 88)⟩⟩,⟨⟨⟨Z244,(R (R Z6953 u24 24) u88 88),Z244,Z244⟩,Z1478,(R u113 Z2527 113),Z3793⟩,⟨⟨(R Z484 u26 26),Z7131,(R Z484 u26 26),(R Z484 u26 26)⟩,(R (R Z1815 u97 97) u100 100),(R u86 Z2797 86),Z5175⟩,⟨⟨(R u79 Z742 79),(R (R Z7528 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2083,(R u124 (R Z3122 u108 108) 124),(R (R Z5583 u26 26) u90 90)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z7708,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2327,Z3318,(R (R Z6378 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6530 u122 122),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1046 u17 17) u22 22),Z7728,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2339,Z3392⟩,⟨⟨(R u86 Z276 86),Z6972,(R u86 Z276 86),(R u86 Z276 86)⟩,Z1490,Z2541,Z3830⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z7144 u122 122),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R (R Z1918 u97 97) u102 102),(R u63 Z2826 63),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z7535 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2109 u33 33),(R u63 Z3140 63),(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z6765 u24 24) u88 88),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u86 Z1126 86) u88 88),Z7766,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,Z2364,Z3496⟩,⟨⟨(R u79 Z343 79),Z7012,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u86 Z1535 86),(R u49 Z2610 49),Z4757⟩,⟨⟨(R u15 Z621 15),(R (R Z7313 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1937 38),(R Z2885 u24 24),Z5294⟩,⟨⟨(R u15 Z767 15),(R (R Z7554 u24 24) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2136,Z3212,(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6806,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z7849,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R Z2396 u102 102),Z3633⟩,⟨⟨Z390,Z7069,Z390,Z390⟩,Z1629,(R u124 Z2678 124),Z5062⟩,⟨⟨Z694,(R (R Z7491 u24 24) u88 88),Z694,Z694⟩,Z2015,(R u113 Z2953 113),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨Z934,Z7612,Z934,Z934⟩,Z2154,(R u127 Z3252 127),Z5958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6898,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1394,Z2495,Z3733⟩,⟨⟨(R u65 Z437 65),Z7101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1762 u97 97) u100 100),(R u113 Z2744 113),Z5144⟩,⟨⟨Z716,(R (R (R Z7511 u24 24) u88 88) u122 122),Z716,Z716⟩,Z2050,(R u127 Z3056 127),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z979,Z7667,Z979,Z979⟩,(R Z2237 u108 108),(R u127 (R u124 Z3291 124) 127),Z6162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6650 u122 122),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),Z7744,(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2345,Z3403⟩,⟨⟨(R u86 Z287 86),Z6985,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1495,(R u49 (R u18 Z2545 18) 49),Z3843⟩,⟨⟨(R u15 Z531 15),Z7155,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u38 Z1925 38),(R u127 Z2841 127),Z5247⟩,⟨⟨(R u79 Z752 79),(R (R Z7539 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2115,(R u127 Z3154 127),(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6793 u24 24) u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),(R Z7795 u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u38 Z2368 38),Z3575⟩,⟨⟨Z354,Z7019,Z354,Z354⟩,(R Z1549 u90 90),(R u113 Z2624 113),Z4780⟩,⟨⟨(R u79 Z645 79),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1941 38),Z2897,(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R u79 Z788 79),(R (R Z7562 u24 24) u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u44 Z2140 44),Z3219,(R (R Z5773 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z6825,Z139,Z139⟩,(R Z1287 u81 81),(R Z2400 u102 102),Z3642⟩,⟨⟨(R Z400 u88 88),(R (R Z7085 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1645,(R u124 Z2691 124),Z5095⟩,⟨⟨Z704,(R (R Z7498 u24 24) u88 88),Z704,Z704⟩,Z2028,(R Z2961 u122 122),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z950,Z7620,Z950,Z950⟩,Z2169,(R u127 Z3257 127),Z6042⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6946 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1425,(R Z2505 u108 108),Z3759⟩,⟨⟨(R u65 Z447 65),Z7111,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1787 u33 33) u36 36),Z2755,(R (R Z5151 u36 36) u100 100)⟩,⟨⟨Z720,(R (R Z7519 u24 24) u88 88),Z720,Z720⟩,Z2076,(R u127 Z3063 127),(R (R Z5567 u26 26) u90 90)⟩,⟨⟨(R u18 Z986 18),Z7689,(R u18 Z986 18),(R u18 Z986 18)⟩,(R u44 (R u12 Z2249 12) 44),(R u127 (R u124 Z3295 124) 127),(R Z6346 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6713,Z35,Z35⟩,⟨(R Z1075 u81 81),Z7752,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2352,Z3452⟩,⟨⟨(R u15 Z309 15),Z6994,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1500,(R u49 (R u18 Z2550 18) 49),Z3861⟩,⟨⟨(R u79 Z556 79),Z7168,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u38 Z1929 38),(R u127 Z2850 127),Z5267⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z7544 u24 24) u88 88),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2122,(R u127 Z3165 127),Z5725⟩⟩,⟨⟨⟨Z88,(R (R Z6797 u24 24) u88 88),Z88,Z88⟩,⟨(R Z1177 u88 88),Z7813,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2380,Z3614⟩,⟨⟨Z375,(R Z7026 u122 122),Z375,Z375⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2635 113),(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R u79 Z656 79),(R (R Z7398 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1977,(R Z2909 u88 88),Z5447⟩,⟨⟨(R Z810 u76 76),(R (R (R Z7566 u24 24) u88 88) u122 122),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2146,(R Z3226 u122 122),(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,Z6866,Z179,Z179⟩,Z1375,(R u127 (R u79 Z2437 79) 127),Z3680⟩,⟨⟨(R Z404 u88 88),(R (R Z7089 u24 24) u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1656 u88 88),(R u49 Z2719 49),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z708,(R (R Z7502 u24 24) u88 88),Z708,Z708⟩,(R u38 Z2033 38),(R (R Z2989 u26 26) u60 60),(R (R Z5535 u26 26) u90 90)⟩,⟨⟨(R Z965 u81 81),(R Z7631 u122 122),(R Z965 u81 81),(R Z965 u81 81)⟩,(R (R Z2185 u108 108) u122 122),(R u127 Z3263 127),Z6070⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6950 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1441 u76 76) u90 90),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3765⟩,⟨⟨Z455,(R Z7127 u122 122),Z455,Z455⟩,(R (R Z1812 u97 97) u100 100),(R u86 Z2788 86),Z5165⟩,⟨⟨(R u15 Z728 15),(R (R Z7524 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2080 u102 102),(R u124 (R Z3119 u122 122) 124),(R (R Z5577 u26 26) u90 90)⟩,⟨⟨Z1016,(R Z7696 u122 122),Z1016,Z1016⟩,Z2318,(R u127 Z3299 127),(R (R Z6362 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6734 u24 24) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1122 86),(R Z7758 u122 122),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2358,Z3488⟩,⟨⟨(R u79 Z334 79),Z6999,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1516,(R u113 Z2573 113),Z3875⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z7308 u24 24) u88 88),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u38 Z1933 38),Z2880,(R (R Z5272 u36 36) u100 100)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z7549 u24 24) u88 88),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,(R Z2131 u97 97),Z3194,Z5739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6802 u24 24) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z7831 u122 122),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2387,Z3618⟩,⟨⟨(R Z379 u24 24),(R Z7035 u122 122),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u127 (R u79 Z1599 79) 127),(R Z2670 u36 36),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),(R (R Z7408 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2006,(R u49 Z2920 49),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z7605,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,(R u44 Z2150 44),(R u63 Z3238 63),(R (R Z5787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6891,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1389,Z2454,Z3699⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1758,(R u113 Z2733 113),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨Z712,(R (R Z7506 u24 24) u88 88),Z712,Z712⟩,Z2040,(R u127 (R u124 Z3045 124) 127),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨Z970,Z7650,Z970,Z970⟩,(R u44 Z2191 44),(R u63 Z3268 63),Z6117⟩⟩,⟨⟨⟨Z247,(R (R Z6955 u24 24) u88 88),Z247,Z247⟩,Z1479,(R u113 Z2530 113),Z3794⟩,⟨⟨Z492,Z7133,Z492,Z492⟩,(R Z1817 u97 97),(R Z2800 u102 102),Z5177⟩,⟨⟨(R u79 Z743 79),(R (R Z7529 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2104 u33 33),(R u124 (R (R Z3123 u108 108) u122 122) 124),(R (R Z5585 u26 26) u90 90)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z7710,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2328,Z3320,(R (R Z6386 u24 24) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6566 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z7729 u122 122),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,Z2340,Z3395⟩,⟨⟨(R u86 Z281 86),Z6974,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1491,(R u49 Z2542 49),Z3831⟩,⟨⟨(R Z510 u90 90),Z7148,(R Z510 u90 90),(R Z510 u90 90)⟩,(R (R Z1919 u97 97) u102 102),(R u127 Z2834 127),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z749 79),(R (R Z7536 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2110,(R u127 Z3151 127),Z5690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z7768 u122 122),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,(R u38 Z2365 38),Z3517⟩,⟨⟨(R u79 Z344 79),Z7014,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u86 Z1540 86),(R u113 Z2621 113),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z7314 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1938 38),Z2886,Z5297⟩,⟨⟨(R u15 Z768 15),(R (R Z7555 u24 24) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u44 Z2137 44),Z3213,(R (R Z5768 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6810,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1283 u81 81) u90 90),Z2397,Z3637⟩,⟨⟨Z392,(R (R Z7082 u24 24) u88 88),Z392,Z392⟩,(R Z1630 u24 24),(R u124 Z2682 124),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨Z695,(R (R Z7494 u24 24) u88 88),Z695,Z695⟩,Z2024,(R u113 Z2955 113),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z935,Z7614,Z935,Z935⟩,Z2155,(R u127 Z3253 127),(R (R Z5974 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6899,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u12 Z1400 12),(R Z2501 u108 108),Z3735⟩,⟨⟨(R u65 Z440 65),Z7103,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1763 u97 97) u102 102),(R u113 Z2745 113),Z5147⟩,⟨⟨Z717,(R (R Z7512 u24 24) u88 88),Z717,Z717⟩,Z2064,(R u127 Z3057 127),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z980,Z7671,Z980,Z980⟩,(R Z2238 u108 108),(R u127 Z3292 127),(R Z6166 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6662,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),Z7746,(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2347,Z3417⟩,⟨⟨(R u86 Z290 86),Z6988,(R u86 Z290 86),(R u86 Z290 86)⟩,Z1496,(R u49 Z2546 49),Z3847⟩,⟨⟨(R u79 Z550 79),Z7156,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u38 Z1926 38),(R u127 Z2846 127),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z7540 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2116,(R u127 Z3162 127),(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6794 u24 24) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z7799,Z1167,Z1167⟩,Z2375,Z3589⟩,⟨⟨Z364,Z7020,Z364,Z364⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2632 113),Z4781⟩,⟨⟨(R u79 Z646 79),Z7340,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1942 38),Z2902,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2142,Z3223,(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6826,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1341,(R u63 (R u15 Z2411 15) 63),Z3644⟩,⟨⟨Z401,(R (R Z7086 u24 24) u88 88),Z401,Z401⟩,(R Z1653 u88 88),(R Z2696 u100 100),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z705,(R (R Z7499 u24 24) u88 88),Z705,Z705⟩,Z2029,(R Z2986 u60 60),(R (R Z5525 u26 26) u90 90)⟩,⟨⟨Z951,(R Z7622 u122 122),Z951,Z951⟩,Z2171,(R u127 Z3259 127),(R (R Z6046 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6947 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u124 Z1427 124),(R u49 Z2509 49),Z3761⟩,⟨⟨(R u65 Z449 65),Z7112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1788 u33 33) u36 36),(R u38 Z2761 38),(R (R Z5153 u36 36) u100 100)⟩,⟨⟨Z721,(R (R Z7520 u24 24) u88 88),Z721,Z721⟩,(R (R Z2077 u100 100) u102 102),(R u124 Z3106 124),(R (R Z5568 u26 26) u90 90)⟩,⟨⟨Z1004,Z7690,Z1004,Z1004⟩,(R u44 (R u12 Z2255 12) 44),(R u127 (R u124 Z3296 124) 127),(R (R Z6350 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6717 u24 24) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1110 86),(R Z7753 u122 122),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u38 Z2353 38),Z3456⟩,⟨⟨(R u15 Z320 15),Z6995,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1503,(R u49 (R u18 Z2551 18) 49),Z3866⟩,⟨⟨(R u79 Z557 79),(R Z7171 u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u38 Z1930 38),(R u127 Z2852 127),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2125,(R u127 Z3166 127),Z5732⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6798 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),(R Z7817 u122 122),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2381,Z3615⟩,⟨⟨(R Z376 u24 24),Z7031,(R Z376 u24 24),(R Z376 u24 24)⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2636 113),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u79 Z657 79),(R (R Z7402 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1978,(R Z2910 u88 88),(R (R Z5454 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),Z7599,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,(R u44 Z2147 44),(R Z3228 u122 122),(R (R Z5782 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6873 u122 122),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1376,(R u127 (R u79 Z2443 79) 127),Z3682⟩,⟨⟨(R Z405 u88 88),(R (R Z7091 u24 24) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,(R Z1657 u88 88),(R u113 Z2727 113),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨Z709,(R (R Z7503 u24 24) u88 88),Z709,Z709⟩,(R u38 Z2034 38),(R Z2990 u26 26),(R (R Z5537 u26 26) u90 90)⟩,⟨⟨(R Z966 u81 81),Z7644,(R Z966 u81 81),(R Z966 u81 81)⟩,(R (R Z2186 u108 108) u122 122),Z3264,Z6094⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6951 u24 24) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1452,(R u113 Z2525 113),Z3767⟩,⟨⟨Z459,Z7129,Z459,Z459⟩,(R (R Z1813 u97 97) u100 100),(R u86 Z2792 86),Z5173⟩,⟨⟨(R u15 Z732 15),(R (R Z7525 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2081 u100 100),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R (R Z5580 u26 26) u90 90)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z7701,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2319,(R u127 Z3300 127),(R (R Z6370 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z7763,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,(R u38 Z2359 38),Z3489⟩,⟨⟨(R u79 Z335 79),(R Z7000 u122 122),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u86 Z1528 86),(R (R Z2593 u82 82) u122 122),Z3878⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z7309 u24 24) u88 88),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R u38 Z1934 38),(R Z2882 u24 24),(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z7550 u24 24) u88 88),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,(R Z2133 u97 97),Z3196,Z5751⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6803 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R Z7832 u122 122),Z1274,Z1274⟩,Z2390,Z3619⟩,⟨⟨Z380,(R Z7036 u122 122),Z380,Z380⟩,Z1606,(R (R Z2671 u36 36) u60 60),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z669,(R (R Z7409 u24 24) u88 88),Z669,Z669⟩,Z2007,(R u49 Z2921 49),(R (R Z5472 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z7606,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,(R u44 Z2151 44),(R u127 Z3248 127),Z5825⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6893,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1390,(R u44 Z2465 44),Z3703⟩,⟨⟨(R u1 Z426 1),Z7098,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),(R u113 Z2738 113),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨Z713,(R (R Z7508 u24 24) u88 88),Z713,Z713⟩,(R u38 Z2044 38),(R u127 (R u124 Z3049 124) 127),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u18 Z972 18),(R Z7651 u122 122),(R u18 Z972 18),(R u18 Z972 18)⟩,Z2230,(R u63 Z3272 63),Z6118⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R Z6956 u24 24) u88 88),(R u38 Z256 38),(R u38 Z256 38)⟩,Z1480,(R u113 Z2531 113),Z3823⟩,⟨⟨Z503,Z7135,Z503,Z503⟩,Z1871,Z2806,Z5183⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2105 u33 33),Z3124,(R (R Z5598 u36 36) u100 100)⟩,⟨⟨Z1023,Z7714,Z1023,Z1023⟩,Z2329,Z3324,(R (R Z6390 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21010 ok21010)
