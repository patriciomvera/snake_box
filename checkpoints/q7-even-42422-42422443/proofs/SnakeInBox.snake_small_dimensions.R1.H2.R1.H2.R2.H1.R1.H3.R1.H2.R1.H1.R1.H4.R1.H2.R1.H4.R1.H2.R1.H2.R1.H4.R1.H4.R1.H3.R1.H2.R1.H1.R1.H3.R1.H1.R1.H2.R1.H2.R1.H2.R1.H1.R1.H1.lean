import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s21734 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 7822239234749645635624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 50033618231379) (lf 122610311331932) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 990900775847247940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5033271307) (lf 113262784528430) (lf 5033271307) (lf 5033271307)) (node (lf 3557072917) (lf 1116994970222805044) (lf 3557072917) (lf 3557072917)) (node (lf 8191345281055680184474) (lf 9932275724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224719037)) (node (node (lf 117108525670533) (lf 8264898028930557345808) (lf 117108525670533) (lf 117108525670533)) (node (lf 139100906021037) (lf 105012488142856) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 1269903) (lf 131948912115736) (lf 1269903) (lf 1269903)) (node (lf 7315480645) (lf 1004406082137194534) (lf 7315480645) (lf 7315480645)) (node (lf 1925227) (lf 1044928579018194986) (lf 1925227) (lf 1925227)) (lf 3424599))) (node (node (node (lf 1089541) (lf 119859854393368) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9298113868637915480104) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 7305577260705321746440) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1098999263142838340) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 123158389325876) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 1135023662652096564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 846770192460890124) (lf 68725987057693) (lf 68725987057693)) (lf 2105591)) (node (node (lf 1677893641) (lf 954848888546885656) (lf 1677893641) (lf 1677893641)) (node (lf 1728707) (lf 122608834625548) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 891794097328144404) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 794657) (lf 1135039055815114776) (lf 794657) (lf 794657)) (node (lf 12249052440094292082700) (lf 12819251250) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1957999) (lf 12617351228) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1135014318951071772) (lf 2617319431) (lf 2617319431)) (node (lf 12617883818) (lf 981879282806980652) (lf 12617883818) (lf 12617883818)) (node (lf 134705007206549) (lf 7305676339897124077576) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 9003002015344788996178) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035389081661512728584) (lf 116561319460936) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 991273) (lf 9150666024534118629430) (lf 991273) (lf 991273)) (node (lf 9298167940976811344028) (lf 909830483788398604) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067569)) (node (node (lf 12550627467) (lf 927836086473162776) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 14966489108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 108862657576996) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 125905692598437) (lf 837755296490618908) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092016033906830) (lf 1004411580500721714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 115462277578826) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 94568939323436) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213598867) (lf 9150566939844758159404) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034138836) (lf 990866690986770440) (lf 15034138836) (lf 15034138836)) (lf 16846315707)) (node (node (lf 14161191059) (lf 1080983768276009050) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1004393985495842824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 114356457701388) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 116553870114840) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6107553867) (lf 1004406082002976804) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 909817291930681380) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663)) (node (node (lf 1384489) (lf 774711499716657192) (lf 1384489) (lf 1384489)) (node (lf 6510223377) (lf 945864786217418822) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 15570141288) (lf 16577896691) (lf 16577896691)) (lf 107212047581200)))) (node (node (node (node (lf 1335429) (lf 107212852920344) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 954855485617012776) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 134155384815724) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 936859778536783940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 123158389325870) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 123151745351732) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 909808493555515404) (lf 1810525) (lf 1810525)) (lf 1153060609606975676)) (node (node (lf 954848892909928580) (lf 774698305577123856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150198956) (lf 122605478772748) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990891) (lf 846758098370002964) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1564823) (lf 981901273039798296) (lf 1564823) (lf 1564823)) (node (lf 7315480589) (lf 1004413778718703654) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 103366038880306) (lf 16040943787) (lf 16040943787)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 136352529055768) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 8855446054063609479208) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 9002677715489687502856) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 7674755370644922777670) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 136347495456820) (lf 5301985295) (lf 5301985295)) (node (lf 8120623157) (lf 1117012562409111604) (lf 8120623157) (lf 8120623157)) (node (lf 123709890978005) (lf 12616957964) (lf 123709890978005) (lf 123709890978005)) (lf 2056439)) (node (node (lf 3959660571) (lf 774711497837576216) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 120959097602060) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 990873289130475540) (lf 6778560549) (lf 6778560549)) (lf 3391789)) (node (node (lf 303139) (lf 7600815248872875294748) (lf 303139) (lf 303139)) (node (lf 100948774286038799349235726) (lf 1826884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 13959299140) (lf 7449731119) (lf 7449731119)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 107213658423336) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1135001672419278892) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 9127362568) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284712)) (node (node (lf 87970662170760) (lf 123158389325896) (lf 87970662170760) (lf 87970662170760)) (node (lf 67623924949035) (lf 1117009263874179144) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 114354578554892) (lf 794719) (lf 794719)) (lf 1056889)) (node (node (lf 33537050976269) (lf 1008900880973791256) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 1004411578487455764) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 11006738468) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 1026913085091496068) (lf 1080949679992504348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583965263) (lf 122609103093828) (lf 7583965263) (lf 7583965263)) (node (lf 132507124957392) (lf 134153975529546) (lf 132507124957392) (lf 132507124957392)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 963864889196724268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089973376418857106) (lf 116553870114862) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16644833492) (lf 7674737322161552801800) (lf 16644833492) (lf 16644833492)) (lf 9298289549712696230074)) (node (node (lf 14161240211) (lf 1135030262339436640) (lf 14161240211) (lf 14161240211)) (node (lf 4094124085) (lf 860285394489851912) (lf 4094124085) (lf 4094124085)) (node (lf 15101206689) (lf 90169885884436) (lf 15101206689) (lf 15101206689)) (lf 3178761)) (node (node (lf 990895282651873428) (lf 136347495333912) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 129207314800843) (lf 1004411579561197604) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 11140628518) (lf 132506789404841) (lf 132506789404841)) (lf 3391821)) (node (node (lf 7046766631) (lf 9297933724652820332584) (lf 7046766631) (lf 7046766631)) (node (lf 62127843385361) (lf 108864469827654) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 9002857882564526833714) (lf 16577880275) (lf 16577880275)) (lf 774708755769425936)))) (node (node (node (node (lf 1335431) (lf 10939121688) (lf 1335431) (lf 1335431)) (node (lf 129205167022219) (lf 7822347321140702724136) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056162730178) (lf 9126903816) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 990906273405468740) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140957195) (lf 107214866432052) (lf 1140957195) (lf 1140957195)) (node (lf 30239992635415) (lf 963883575726948404) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869909) (lf 846766893925957644) (lf 6241869909) (lf 6241869909)) (lf 1153060609204125884)) (node (node (lf 12282159251) (lf 927820693310603280) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 122606686879756) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 909808493555908628) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 1135023662652096536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628113) (lf 122606687453222) (lf 7315628113) (lf 7315628113)) (node (lf 1126030764498567338) (lf 127555295051826) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 107212853116956) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 9298275998224501112872) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 738665110243147784) (lf 14832804051) (lf 14832804051)) (node (lf 16577781975) (lf 9003002008747719229510) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 1080963977066709046) (lf 13892706443) (lf 13892706443)) (node (lf 3691323417) (lf 1117024657037197364) (lf 3691323417) (lf 3691323417)) (node (lf 121510733455517) (lf 13959299084) (lf 121510733455517) (lf 121510733455517)) (lf 2023663)) (node (node (lf 6107127819) (lf 954855485616750616) (lf 6107127819) (lf 6107127819)) (node (lf 98531217785703672605851654) (lf 12818677772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155989721252) (lf 8560036937906308562980) (lf 134155989721252) (lf 134155989721252)) (lf 3457327)) (node (node (lf 1351843) (lf 8264898035527627112476) (lf 1351843) (lf 1351843)) (node (lf 131405666967755) (lf 14966980688) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 884804) (lf 16040943823) (lf 16040943823)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 1008898686447255592) (lf 13355835527) (lf 13355835527)) (node (lf 1360147563759845390) (lf 7822257251347178405932) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14430134423) (lf 115457848393736) (lf 14430134423) (lf 14430134423)) (lf 8255332411)) (node (node (lf 114359947894920) (lf 1008919579315667022) (lf 114359947894920) (lf 114359947894920)) (node (lf 103916399648923) (lf 9150666041026793046100) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 134148203773964) (lf 1843423) (lf 1843423)) (lf 17249050873)) (node (node (lf 85835946946058649289785356) (lf 3490037784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535120437257) (lf 122605479493652) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 9002857874867945439268) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 9297996768450533867548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523123217) (lf 122610311200836) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 13959528528) (lf 1990771) (lf 1990771)) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 1080958479508570156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3557187605) (lf 837769590141796404) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961242) (lf 7674755336560062316552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005)) (node (node (lf 29139004497941) (lf 774698303697911824) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074925) (lf 1004411577682149384) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 6936741465019331723284) (lf 843843) (lf 843843)) (lf 3178765)) (node (node (lf 188431) (lf 954863182198259736) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 1044940127917113380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835899561) (lf 801731997700866086) (lf 136904835899561) (lf 136904835899561)) (lf 3440975)) (node (node (lf 57727112224777) (lf 837761893560385576) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595473) (lf 1004423676739420234) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 990895278289092668) (lf 16309182643) (lf 16309182643)) (lf 819744752043212816)))) (node (node (node (node (lf 1597579) (lf 113262784528408) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 7896161319033439420456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 1044909887320064008) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 990907372917112900) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3020038157) (lf 116561319460916) (lf 3020038157) (lf 3020038157)) (node (lf 855784546461073558) (lf 981901273039798324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605853) (lf 90167201529868) (lf 68725718605853) (lf 68725718605853)) (lf 1007727)) (node (node (lf 14429905047) (lf 756690501989793816) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1826828) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1044916484390289428) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 2214797329) (lf 1080987063388209176) (lf 2214797329) (lf 2214797329)) (node (lf 6241689613) (lf 105014769516586) (lf 6241689613) (lf 6241689613)) (node (lf 68727060930605) (lf 111063291478076) (lf 68727060930605) (lf 68727060930605)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 981874339434151964) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 837764092583641132) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704470319253) (lf 91268592222216) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131113) (lf 8117513259410799607882) (lf 8121131113) (lf 8121131113))) (node (node (lf 44531361882121) (lf 1008908582051905594) (lf 44531361882121) (lf 44531361882121)) (node (lf 991285) (lf 1116992771199664182) (lf 991285) (lf 991285)) (node (lf 139103322218653) (lf 16375513100) (lf 139103322218653) (lf 139103322218653)) (lf 1958079)) (node (node (lf 12550643867) (lf 94561087356952) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 860277698713649172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927751) (lf 7305676355290286866468) (lf 7449927751) (lf 7449927751)) (lf 3309875)) (node (node (lf 88255274378863047984037892) (lf 774704902646890524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125297862) (lf 16376389748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 120959567364166) (lf 62129856946281) (lf 62129856946281)) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 94568939159596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 1135001672419442732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711868629) (lf 891787497708224520) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 5570453523) (lf 1135023667417153620) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 122604673400840) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695248) (lf 990902974870536204) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 17249018081)) (node (node (lf 121508719730843) (lf 138546786975768) (lf 121508719730843) (lf 121508719730843)) (node (lf 12101424440460528091144) (lf 860280998322323492) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66528037642281) (lf 90167201792036) (lf 66528037642281) (lf 66528037642281)) (lf 3342661)) (node (node (lf 1035927981128999074) (lf 8855392004271011168284) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6510223433) (lf 14966161476) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 134154512400466) (lf 7986896979) (lf 7986896979)) (lf 3473791))) (node (node (node (lf 92368641532038) (lf 10939170862) (lf 92368641532038) (lf 92368641532038)) (node (lf 64324987412501) (lf 1080963973643681844) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 9002956938666584981512) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245789)) (node (node (lf 83418980732527781374738436) (lf 6198808649475800924176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8389107757) (lf 945860934235734024) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 108861583835156) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 1319055) (lf 1116992771199516696) (lf 1319055) (lf 1319055)) (node (lf 5436432453) (lf 1099000915631702052) (lf 5436432453) (lf 5436432453)) (node (lf 1080992019110461608) (lf 11409391658) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162451)) (node (node (lf 128104447402121) (lf 981877083783725096) (lf 128104447402121) (lf 128104447402121)) (node (lf 131955422773392) (lf 115461539594322) (lf 131955422773392) (lf 131955422773392)) (node (lf 66528305913909) (lf 909830486070214716) (lf 66528305913909) (lf 66528305913909)) (lf 927831143100301328))))) (node (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 127554691580040) (lf 9150404808059149271080) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026200147) (lf 127556167499880) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028083) (lf 1044943972181000260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 116561319460910) (lf 5033517067) (lf 5033517067)) (node (lf 7852171301) (lf 1135009369000722484) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956933029675162) (lf 846758097832804364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 85771907383428) (lf 8855193839290336739344) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 122604674187272) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 9932996628) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 1564827) (lf 136347495497752) (lf 1564827) (lf 1564827)) (node (lf 5033730061) (lf 105014501081126) (lf 5033730061) (lf 5033730061)) (node (lf 7315742763) (lf 93465736675370) (lf 7315742763) (lf 7315742763)) (lf 3490135))) (node (node (node (lf 872488965) (lf 123156241842200) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9298122875837170237480) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 7748299118475156291592) (lf 46734814781461) (lf 46734814781461)) (node (lf 113038991888536552793096246) (lf 127550597431364) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301739535) (lf 131954482479156) (lf 5301739535) (lf 5301739535)) (node (lf 450613) (lf 1008923970718318644) (lf 450613) (lf 450613)) (node (lf 8389369941) (lf 93463052107788) (lf 8389369941) (lf 8389369941)) (lf 2105583)) (node (node (lf 2214797321) (lf 1008892084880637976) (lf 2214797321) (lf 2214797321)) (node (lf 5704851525) (lf 111063492804620) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 909808495837659156) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 10805813393) (lf 1135043453861691416) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 14966734898) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 134153036005436) (lf 7584211023) (lf 7584211023)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 774711505823563816) (lf 4764803079) (lf 4764803079)) (node (lf 103365704237220) (lf 1008900880973856812) (lf 103365704237220) (lf 103365704237220)) (node (lf 1098999269653364884) (lf 8560054936911655288840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018101) (lf 9003056064037875679324) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035389081661512712200) (lf 117660831105096) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 991257) (lf 1008919572671742024) (lf 991257) (lf 991257)) (node (lf 1135030266232520860) (lf 103361341259788) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 14698111115) (lf 954857684640038936) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453701) (lf 1004406080929234964) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 114360215797796) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 774711505958748292) (lf 85766739230748) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1712209) (lf 122607492759602) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 120959835799626) (lf 132507192074449) (lf 132507192074449)) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 107213927022636) (lf 40133852274697) (lf 40133852274697)) (node (lf 837769598262853778) (lf 8855446056262632734764) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354475983060) (lf 1044909887320522760) (lf 136354475983060) (lf 136354475983060)) (lf 16846250203)) (node (node (lf 12013723795) (lf 1135026965952036954) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 860280996443275272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305041) (lf 1098992666072973324) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 990879889489084564) (lf 119852807651352) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7181295691) (lf 105014366863396) (lf 7181295691) (lf 7181295691)) (node (lf 108807751456828358694338600) (lf 1098968476817391652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375433)) (node (node (lf 2751782949) (lf 7600833269868454576168) (lf 2751782949) (lf 2751782949)) (node (lf 7583965201) (lf 1004418178912763974) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 134155988795496) (lf 16846332147) (lf 16846332147)) (lf 734172510832263184)))) (node (node (node (node (lf 1597573) (lf 107213658325016) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 981877083783888936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361361107) (lf 666607512983797768) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 990902974870536260) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624369291) (lf 131954482479150) (lf 13624369291) (lf 13624369291)) (node (lf 3691405351) (lf 131948912115764) (lf 3691405351) (lf 3691405351)) (node (lf 6510321755) (lf 81371108376588) (lf 6510321755) (lf 6510321755)) (lf 9445872513900345000124)) (node (node (lf 116558702747780) (lf 1008885487811067920) (lf 116558702747780) (lf 116558702747780)) (node (lf 138551150198940) (lf 105014366601228) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 846758101054357524) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 1826967) (lf 1008922871206674456) (lf 1826967) (lf 1826967)) (node (lf 6241787973) (lf 1004418176765280294) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 11945934898) (lf 16846250187) (lf 16846250187)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 138551552344088) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 9150593959243499175976) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045589) (lf 6125057697579801018376) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 7748569368537659473990) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 136352529055796) (lf 9731956875) (lf 9731956875)) (node (lf 450601) (lf 1080987063388209204) (lf 450601) (lf 450601)) (node (lf 139103322218715) (lf 557068) (lf 139103322218715) (lf 139103322218715)) (lf 2056431)) (node (node (lf 6107144219) (lf 92362466721816) (lf 6107144219) (lf 6107144219)) (node (lf 43435608825863) (lf 122610311200780) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443580645) (lf 9003001981259928535060) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 13289119814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 14093533252) (lf 16175194347) (lf 16175194347)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 819747502097350696) (lf 11208302727) (lf 11208302727)) (node (lf 1360112928808026126) (lf 819749695013699628) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12618104422856248573974) (lf 108860778528776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315)) (node (node (lf 114358941237384) (lf 131954482479176) (lf 114358941237384) (lf 114358941237384)) (node (lf 11585104750433446281242) (lf 1080987063388209224) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778331) (lf 120952453627916) (lf 778331) (lf 778331)) (lf 8657969249)) (node (node (lf 51129237020685) (lf 1080958476085461016) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120453641) (lf 1004413777510744084) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 1026915284114751620) (lf 1116978477548339228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465169) (lf 114362027737156) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 115462680232016) (lf 140753663541456) (lf 140753663541456)) (lf 3219847))) (node (node (node (lf 79791760605869319544422404) (lf 981879287706239020) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061901273685835922) (lf 123151745187886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 8560181037701221892104) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 14161436819) (lf 1135030264486920288) (lf 14161436819) (lf 14161436819)) (node (lf 4094124077) (lf 1004406080123928584) (lf 4094124077) (lf 4094124077)) (node (lf 9445746397716005126304) (lf 6936714443421567451156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211529)) (node (node (lf 990895282853224596) (lf 138546787024920) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 120410416439435) (lf 945860936114782244) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915945) (lf 108862791794726) (lf 136904835915945) (lf 136904835915945)) (lf 3490125)) (node (node (lf 57727112241161) (lf 92362466770984) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 122608834936902) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 945853783786160178) (lf 16577880243) (lf 16577880243)) (lf 107212047761424)))) (node (node (node (node (lf 1597575) (lf 13086605336) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 8265069178910537269288) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8929188018558074372242) (lf 74771354189832) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 1044949469739221060) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957189) (lf 13086818356) (lf 1140957189) (lf 1140957189)) (node (lf 65424633258023) (lf 981897974504865844) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 90164517175308) (lf 68725718605909) (lf 68725718605909)) (lf 1056887)) (node (node (lf 14429642899) (lf 1008885487811231760) (lf 14429642899) (lf 14429642899)) (node (lf 175930450870304) (lf 105014769303564) (lf 175930450870304) (lf 175930450870304)) (node (lf 8929278100447367282850) (lf 936830091722784788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847)) (node (node (lf 2214830097) (lf 981902372551442456) (lf 2214830097) (lf 2214830097)) (node (lf 6241787917) (lf 1099000915765919782) (lf 6241787917) (lf 6241787917)) (node (lf 7584194667) (lf 11946262578) (lf 7584194667) (lf 7584194667)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 94561490026540) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16443416787) (lf 7305649318299359805448) (lf 16443416787) (lf 16443416787)) (node (lf 16577781943) (lf 1044943972449714246) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 107214866546746) (lf 13892706439) (lf 13892706439)) (node (lf 8120623129) (lf 1135039055815114804) (lf 8120623129) (lf 8120623129)) (node (lf 139103053766813) (lf 14764703756) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 6107389979) (lf 1008898681950502936) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 14966161420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 93469494558756) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 1368227) (lf 9297915703657241051164) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 14966997074) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 16375513156) (lf 16040911055) (lf 16040911055)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 1008913530189774888) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1008900880974020652) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 127552476479496) (lf 14430036119) (lf 14430036119)) (lf 8255266875)) (node (node (lf 1204243) (lf 1080977173353726030) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 9150593986731289870426) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 1044943972181000204) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 116553870065688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 1098983322371915796) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 891802890871013412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205)) (node (node (lf 100616656707719) (lf 1008892084880998428) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192783) (lf 127556167467076) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 134154378182736) (lf 7986913395) (lf 7986913395)) (lf 3359103))) (node (node (node (lf 79174032212100) (lf 1116987276527599660) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852171315) (lf 100060390408244) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357895706) (lf 909801898767892488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 79168327057424) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 909832137216704520) (lf 4094074909) (lf 4094074909)) (node (lf 843811) (lf 97866467393556) (lf 843811) (lf 843811)) (lf 3375377)) (node (node (lf 10551960966120767406094) (lf 981884780365135896) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053955576127045770) (lf 105014367191076) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803241) (lf 103365502009386) (lf 136905372803241) (lf 136905372803241)) (lf 3457359)) (node (node (lf 7046766601) (lf 92363808997416) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353681) (lf 111063493083210) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056519836713138) (lf 103361341325372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 837759150552727568)))) (node (node (node (node (lf 1335443) (lf 116561319460888) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 8265096200508301541416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 74774038544392) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 1098993765584617540) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3020136461) (lf 117660831105076) (lf 3020136461) (lf 3020136461)) (node (lf 1107989974220161190) (lf 1008922871206674484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 11140382732) (lf 6510321749) (lf 6510321749)) (lf 974959)) (node (node (lf 963870385950048390) (lf 774704900767711256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 122607492284428) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 81371108769812) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 270361) (lf 1117015860944044056) (lf 270361) (lf 270361)) (node (lf 7315431437) (lf 122606955561002) (lf 7315431437) (lf 7315431437)) (node (lf 7584194605) (lf 114361826410556) (lf 7584194605) (lf 7584194605)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 1008895937198424092) (lf 11074183301) (lf 11074183301)) (node (lf 103365704237220) (lf 94562832252972) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443482325) (lf 8560036922513145774088) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554793) (lf 1098989367538319434) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907356971112272592904) (lf 1116994973108994106) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3557105689) (lf 9150512902146787754038) (lf 3557105689) (lf 3557105689)) (node (lf 139103053717661) (lf 846774590507466764) (lf 139103053717661) (lf 139103053717661)) (lf 1827007)) (node (node (lf 14698127515) (lf 94561490010136) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 1004392886789505044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798663) (lf 97867541135396) (lf 7986798663) (lf 7986798663)) (lf 3326259)) (node (node (lf 88255274414891845003001860) (lf 7822194192156302082076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8191291231262545068174) (lf 1004406082942500914) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 127556637229126) (lf 62129722695761) (lf 62129722695761)) (lf 3539313))) (node (node (node (lf 1122313) (lf 107213926858796) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 9150512896649229615148) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950551) (lf 909801896486141960) (lf 16711950551) (lf 16711950551)) (lf 16980599003)) (node (node (lf 10134659219) (lf 981902379597906006) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 860268901815189512) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 111057922768908) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17248952545)) (node (node (lf 103914654638229) (lf 100059182432280) (lf 103914654638229) (lf 103914654638229)) (node (lf 12101532530700077023240) (lf 12819136548) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129453998121) (lf 1098968476817063972) (lf 62129453998121) (lf 62129453998121)) (lf 3162439)) (node (node (lf 1035920284480454790) (lf 774711498374479912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965257) (lf 134153237332036) (lf 7583965257) (lf 7583965257)) (node (lf 7986896947) (lf 127558113624156) (lf 7986896947) (lf 7986896947)) (lf 3506559))) (node (node (node (lf 92368641532036) (lf 13086654510) (lf 92368641532036) (lf 92368641532036)) (node (lf 4094074917) (lf 1116992771199516724) (lf 4094074917) (lf 4094074917)) (node (lf 138003407855819) (lf 1044909887589253128) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245757)) (node (node (lf 83418980840614172431630340) (lf 702640711539064848) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107741) (lf 1004418174752014344) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 114359142055956) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 1564833) (lf 1135007169977434136) (lf 1564833) (lf 1564833)) (node (lf 7315529803) (lf 1004396186532397094) (lf 7315529803) (lf 7315529803)) (node (lf 1117020816129425576) (lf 134151828045866) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293523)) (node (node (lf 128104447385737) (lf 1008898681950601256) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670224) (lf 122609640243282) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329169461) (lf 8560280145480326545468) (lf 68727329169461) (lf 68727329169461)) (lf 981874338628845584))))) (node (node (node (node (node (lf 1138821) (lf 1116982327450206224) (lf 1138821) (lf 1138821)) (node (lf 127554691563656) (lf 837761894499958824) (lf 127554691563656) (lf 127554691563656)) (node (lf 102158438002440724053245970) (lf 127558314983528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320661) (lf 108858899480644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 117660831105070) (lf 11476787339) (lf 11476787339)) (node (lf 7852171285) (lf 113254932742196) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029609626) (lf 81368424022028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664395965)) (node (node (lf 116558702747794) (lf 9297915697060171284496) (lf 116558702747794) (lf 116558702747794)) (node (lf 139100905906333) (lf 1098983321566609416) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 134150351650836) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 1826971) (lf 954876376337989656) (lf 1826971) (lf 1826971)) (node (lf 7315628107) (lf 122606687125542) (lf 7315628107) (lf 7315628107)) (node (lf 7181262891) (lf 8560181056392919564330) (lf 7181262891) (lf 7181262891)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 123158389325848) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 8265123222106065813544) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 8559955857719852957704) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1099005860212703300) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 136347495333923) (lf 5301723147) (lf 5301723147)) (node (lf 3691421737) (lf 1117010363385823284) (lf 3691421737) (lf 3691421737)) (node (lf 6241820701) (lf 891806189405683724) (lf 6241820701) (lf 6241820701)) (lf 2105567)) (node (node (lf 10330320810210796666888) (lf 1080949679992307736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115941660810297348) (lf 122609103093772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 8117513229723985657876) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 15100813469) (lf 756690502795198492) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 12617244732) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 13288128580) (lf 7584210991) (lf 7584210991)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 878296496611885096) (lf 4765048839) (lf 4765048839)) (node (lf 12617883812) (lf 1080958476085526572) (lf 12617883812) (lf 12617883812)) (node (lf 1761367) (lf 765686710691774472) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 1099005860212736104) (lf 16712114409) (lf 16712114409))) (node (node (lf 114908697059465) (lf 119859854393416) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 1080977167783411784) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 108856349327372) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056893)) (node (node (lf 14698373275) (lf 963864884028997656) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 122605479165972) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 115459727441956) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 1026915284316102818) (lf 954848888547082268) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436465225) (lf 1099000917242314812) (lf 5436465225) (lf 5436465225)) (node (lf 141303419314385) (lf 127556905664586) (lf 141303419314385) (lf 141303419314385)) (lf 3277175))) (node (node (node (lf 40134926016521) (lf 927836092177694764) (lf 40134926016521) (lf 40134926016521)) (node (lf 1089973376620322978) (lf 9150593961442522431532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644751572) (lf 74774039003144) (lf 16644751572) (lf 16644751572)) (lf 16846250171)) (node (node (lf 14161207443) (lf 1080987066810892384) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 12818907144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474257) (lf 120953527566348) (lf 141302345474257) (lf 141302345474257)) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 123151745187864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5302214667) (lf 122606552907812) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205353373736) (lf 765703200681836582) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424585)) (node (node (lf 57727112241189) (lf 8043555127638289121320) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 990900782491205702) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 16375513196) (lf 16443662547) (lf 16443662547)) (lf 878287698908119056)))) (node (node (node (node (lf 1138823) (lf 94568939094040) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 1008898681950765096) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 738665108095467528) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205973) (lf 111057922768964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624500363) (lf 107214597963828) (lf 13624500363) (lf 13624500363)) (node (lf 7986405427) (lf 136347495497780) (lf 7986405427) (lf 7986405427)) (node (lf 68725987057755) (lf 1098959680723648524) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606779068)) (node (node (lf 1237015) (lf 1116971880478572560) (lf 1237015) (lf 1237015)) (node (lf 138551150084252) (lf 122606552645644) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 1564815) (lf 1080980466318344216) (lf 1564815) (lf 1564815)) (node (lf 7315529797) (lf 1004423674323501094) (lf 7315529797) (lf 7315529797)) (node (lf 16846250155) (lf 108863597101106) (lf 16846250155) (lf 16846250155)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 774708756574732316) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 9298167911833444024360) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 6272631650169745866760) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8560226107782356140102) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 138551552344116) (lf 9731956871) (lf 9731956871)) (node (lf 450585) (lf 1117015860944044084) (lf 450585) (lf 450585)) (node (lf 123709890977949) (lf 13288128524) (lf 123709890977949) (lf 123709890977949)) (lf 2056415)) (node (node (lf 3959644179) (lf 819747494782369816) (lf 3959644179) (lf 3959644179)) (node (lf 56630687899719) (lf 127556167467020) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241445) (lf 1098959680724369428) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 352291) (lf 7895963154052764991516) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 14966898758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 14764703812) (lf 16175194343) (lf 16175194343)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 92369916067880) (lf 13355786375) (lf 13355786375)) (node (lf 1360147563759878182) (lf 8264961094718503436332) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14430134471) (lf 111059801817096) (lf 14430134471) (lf 14430134471)) (lf 8389615707)) (node (node (lf 114359947894926) (lf 981897979403911246) (lf 114359947894926) (lf 114359947894926)) (node (lf 11585104750433446215706) (lf 1135039055815114824) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778327) (lf 127550328700940) (lf 778327) (lf 778327)) (lf 1056881)) (node (node (lf 51131384569877) (lf 1116987273641295896) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 1004418175557320724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 6936777502612443775012) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 1368103) (lf 1134992876326256668) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 122609505796164) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731804368) (lf 120960238452816) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 1008900885470511148) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094074931) (lf 136347495333934) (lf 4094074931) (lf 4094074931)) (node (lf 51133398212635) (lf 891787500258377736) (lf 51133398212635) (lf 51133398212635)) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 1135039058432458864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 122604673859592) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 9002749779680795328532) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 270351) (lf 837769590141796376) (lf 270351) (lf 270351)) (node (lf 129206509461643) (lf 1004418176631062564) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803301) (lf 127554489745446) (lf 136905372803301) (lf 136905372803301)) (lf 3359055)) (node (node (lf 2751766537) (lf 92363808948264) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 1098987173548294214) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315731) (lf 1098976173398786098) (lf 16846315731) (lf 16846315731)) (lf 89619861766160)))) (node (node (node (node (lf 1204363) (lf 13086654488) (lf 1204363) (lf 1204363)) (node (lf 1053944578930204834) (lf 8855364989270316662824) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8929206032956583854226) (lf 891787497707765768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 114356457701444) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 24740957921293) (lf 113254932578339) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633159703) (lf 1008919572671742004) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 891802890870751244) (lf 8389369947) (lf 8389369947)) (lf 1056879)) (node (node (lf 12282159239) (lf 1080943082922901520) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 122606955347980) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 945837291111743508) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 270365) (lf 1008926169741606936) (lf 270365) (lf 270365)) (node (lf 7315529741) (lf 14966669354) (lf 7315529741) (lf 7315529741)) (node (lf 8389501035) (lf 134152364916786) (lf 8389501035) (lf 8389501035)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 107212853280796) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 1116987273641312300) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14295916693) (lf 8560027915313891016712) (lf 14295916693) (lf 14295916693)) (node (lf 16577650871) (lf 9003056051943247773766) (lf 16577650871) (lf 16577650871))) (node (node (lf 927820697673220230) (lf 927843788759089210) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 434217) (lf 1135043453861691444) (lf 434217) (lf 434217)) (node (lf 139103322218709) (lf 15570108428) (lf 139103322218709) (lf 139103322218709)) (lf 2023615)) (node (node (lf 10537361555) (lf 1116985074618007576) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 134153237331980) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 6936741473815424745508) (lf 7047274567) (lf 7047274567)) (lf 3522863)) (node (node (lf 1400995) (lf 774704901304713244) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 15570821224) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913796814) (lf 114362497499206) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 1080956280485314600) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 1080958476085690412) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 9127690248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255135803)) (node (node (lf 3422724115) (lf 1135020366734786638) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 12818571332) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 108858899480588) (lf 1827031) (lf 1827031)) (lf 17249050849)) (node (node (lf 85837127663781805736280076) (lf 123151745138712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729796874249) (lf 1099000914557960212) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 909817289648930852) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 127005875314855) (lf 1134992876326420508) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412305) (lf 127558314950724) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 120960372670546) (lf 7852679251) (lf 7852679251)) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 1116999921515298860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 29140480991253) (lf 954863182198259764) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 8560226073697495678984) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672121417788)) (node (node (lf 46732801155093) (lf 1008885487810838544) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 936853734980976648) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 103364025614356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 1319067) (lf 1008906378532012056) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 122606553235492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1117024664621465828) (lf 114360618450986) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490127)) (node (node (lf 92919941079177) (lf 927833887449972776) (lf 92919941079177) (lf 92919941079177)) (node (lf 131956429430990) (lf 122609103372362) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007157) (lf 8117459208518689669180) (lf 2007157) (lf 2007157)) (lf 89619861930000)))) (node (node (node (node (lf 1597587) (lf 117658683621400) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8855392010868080934952) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 6051198663690790535176) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 1044956066809086020) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 119859854393396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989974220161174) (lf 1080980466318344244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 846767993437601804) (lf 8389402717) (lf 8389402717)) (lf 14093889000144529899614)) (node (node (lf 1677910037) (lf 85765396856856) (lf 1677910037) (lf 1677910037)) (node (lf 1630403) (lf 12818350092) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1098959680724041748) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 270353) (lf 1135030259721961496) (lf 270353) (lf 270353)) (node (lf 7315628045) (lf 105014769844266) (lf 7315628045) (lf 7315628045)) (node (lf 8389501029) (lf 120958896275516) (lf 8389501029) (lf 8389501029)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 103365704237220) (lf 927836086473228332) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832803989) (lf 93467615510536) (lf 14832803989) (lf 14832803989)) (node (lf 16712130805) (lf 990906274479308880) (lf 16712130805) (lf 16712130805))) (node (node (lf 10035389073414974177288) (lf 113260637044808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120606745) (lf 9298113876334496874550) (lf 8120606745) (lf 8120606745)) (node (lf 1135030266232520916) (lf 1098976173398310924) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445859000902036996286)) (node (node (lf 12550627475) (lf 819749693805658136) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 1004393986301149204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798631) (lf 103365099356196) (lf 7986798631) (lf 7986798631)) (lf 3359035)) (node (node (lf 88255274414894044026257412) (lf 9150359765465805717532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092566125297806) (lf 122607492431922) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184976) (lf 13288439878) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 819749701120606252) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213631667) (lf 8043735273822407524396) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950549) (lf 936823494653018120) (lf 16711950549) (lf 16711950549)) (lf 16980598971)) (node (node (lf 10403094675) (lf 1008923975214694486) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 1004384089891045384) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 1098989367538040844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1157563659344281824)) (node (node (lf 121508719763613) (lf 102258474123288) (lf 121508719763613) (lf 121508719763613)) (node (lf 12101532530700077006856) (lf 860285396368900132) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500509225) (lf 8560181053094384680996) (lf 66527500509225) (lf 66527500509225)) (lf 3211591)) (node (node (lf 8486322021408760414342) (lf 6715389554328785485864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416017) (lf 134155384815684) (lf 5436416017) (lf 5436416017)) (node (lf 8255332403) (lf 14764834908) (lf 8255332403) (lf 8255332403)) (lf 13086654499))) (node (node (node (lf 1138699) (lf 107214597963822) (lf 1138699) (lf 1138699)) (node (lf 4094074901) (lf 1135007169977434164) (lf 4094074901) (lf 4094074901)) (node (lf 138003407855771) (lf 9003056017858387312648) (lf 138003407855771) (lf 138003407855771)) (lf 139105067049149)) (node (node (lf 83418980840616371454885892) (lf 6346436645261274316816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570810925) (lf 990896930509520904) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876163) (lf 115458653700116) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 1826977) (lf 1135009369000722456) (lf 1826977) (lf 1826977)) (node (lf 5436432397) (lf 14966636582) (lf 5436432397) (lf 5436432397)) (node (lf 1117024664621465768) (lf 6936777505910978658346) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391829)) (node (node (lf 92919873962120) (lf 1116985074618105896) (lf 92919873962120) (lf 92919873962120)) (node (lf 1080987069898670224) (lf 1098993770618060882) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434676557187077582389332) (lf 990895279363031100) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 981891930814890000))))) (node (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 927833887450136616) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 134153237332076) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576213) (lf 1098987168514752580) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624270987) (lf 119859854393390) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 119852807815220) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 891794094777597964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606975708)) (node (node (lf 116558232961156) (lf 774698304234946576) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916332482716) (lf 105013292728332) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892515) (lf 6936777493816350752788) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 1237135) (lf 1008919572671741976) (lf 1237135) (lf 1237135)) (node (lf 6241738765) (lf 1004411579695415334) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 891806191956049962) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 131954482479128) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 9298140890235679752232) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045637) (lf 666607518889443336) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 134148204101700) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 136350381572148) (lf 5301723143) (lf 5301723143)) (node (lf 3691421721) (lf 1008926169741606964) (lf 3691421721) (lf 3691421721)) (node (lf 8389369885) (lf 11945787404) (lf 8389369885) (lf 8389369885)) (lf 2105535)) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 122609640030220) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 9002956945263654748180) (lf 7852564517) (lf 7852564517)) (lf 3375405)) (node (node (lf 15100813457) (lf 756690504137375772) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 1564740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 13556596804) (lf 7449960527) (lf 7449960527)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 92369915904040) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1116987273641361452) (lf 25841409253391) (lf 25841409253391)) (node (lf 12617996332616565440534) (lf 97865662087176) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249018089)) (node (node (lf 114909770817673) (lf 123156241842248) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439015923739) (lf 1080980466318344264) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232471708) (lf 111055641018380) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034801)) (node (node (lf 1286173) (lf 981879282806915096) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 891817739512496148) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 8412490009117514285188) (lf 1008892084880834588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223439) (lf 122608834625604) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 13556875338) (lf 140753663541480) (lf 140753663541480)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 954857689941966892) (lf 40134926082057) (lf 40134926082057)) (node (lf 1089971177395601554) (lf 9298276000423524368428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644833494) (lf 1098953083654275080) (lf 16644833494) (lf 16644833494)) (lf 16846119099)) (node (node (lf 12013756563) (lf 1117015863829921888) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 14966390792) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 134148204101644) (lf 17248821457) (lf 17248821457)) (lf 3293443)) (node (node (lf 990895282853224602) (lf 131948911951896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 58829979607051) (lf 891817740586237988) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803303) (lf 103365233573926) (lf 136905372803303) (lf 136905372803303)) (lf 3457353)) (node (node (lf 2751782921) (lf 8264916056523206393896) (lf 2751782921) (lf 2751782921)) (node (lf 53331750363153) (lf 1004423676470984774) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 8117414167024857743410) (lf 16443662515) (lf 16443662515)) (lf 756694357259911184)))) (node (node (node (node (lf 1204359) (lf 107213926793240) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 1134999473396187176) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 765686706262343688) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461525) (lf 1098989367538040900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 909820593553129611) (lf 102265520603188) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7986405415) (lf 138546787188788) (lf 7986405415) (lf 7986405415)) (node (lf 53332555816989) (lf 11006148620) (lf 53332555816989) (lf 53332555816989)) (lf 1139548161054572732)) (node (node (lf 5838675991) (lf 7822239221555506102288) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 105014500835340) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 891794094777991188) (lf 1990851) (lf 1990851)) (lf 3473695)) (node (node (lf 1826959) (lf 1117009263874179096) (lf 1826959) (lf 1826959)) (node (lf 5436383245) (lf 105014501408806) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 120958225186866) (lf 15772246187) (lf 15772246187)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 89620667072540) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 9298239969427482083368) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509764628) (lf 90169080578056) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 8117513257211776352326) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 1008906383028650038) (lf 13892722831) (lf 13892722831)) (node (lf 991287) (lf 1135030259721961524) (lf 991287) (lf 991287)) (node (lf 139103053766869) (lf 13556596748) (lf 139103053766869) (lf 139103053766869)) (lf 2056383)) (node (node (lf 6107127827) (lf 92363808899096) (lf 6107127827) (lf 6107127827)) (node (lf 47833655336967) (lf 127558314950668) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3408175)) (node (node (lf 417827) (lf 8043537106642709839900) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 13557555274) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 15570108484) (lf 16175194319) (lf 16175194319)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 954855490918711336) (lf 11208351879) (lf 11208351879)) (node (lf 1360147563759878158) (lf 9150404810258172526636) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16577650899) (lf 114358336749576) (lf 16577650899) (lf 16577650899)) (lf 8389615675)) (node (node (lf 936836693155233928) (lf 1008919577168183374) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648939) (lf 8855446074954330406990) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 7248314380) (lf 778319) (lf 778319)) (lf 1056865)) (node (node (lf 51131384569869) (lf 1135001672419213336) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729796874309) (lf 105013293449236) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9002812838871671652388) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 30239724216359) (lf 9150404801462079504412) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434569) (lf 122609640030276) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663492304) (lf 127557308317776) (lf 140753663492304) (lf 140753663492304)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 1008913530458210348) (lf 92918464454789) (lf 92918464454789)) (node (lf 3557187621) (lf 138546787024942) (lf 3557187621) (lf 3557187621)) (node (lf 104576584825608357357961290) (lf 9002902895471056437256) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 68727329366077)) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 891817738707189768) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 91269397528596) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 221199) (lf 100060390408216) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1004423674189283364) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789388457) (lf 11140956198) (lf 132506789388457) (lf 132506789388457)) (lf 3408207)) (node (node (lf 7046766629) (lf 819747494782468136) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573265) (lf 1099000917913403462) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 909830483788464188) (lf 16846315699) (lf 16846315699)) (lf 107212047810576)))) (node (node (node (node (lf 1335435) (lf 13086818328) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 9298086847040151207976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8929206034056095482002) (lf 909801896485683208) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 1098992666072973380) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946296333) (lf 113262784528436) (lf 1946296333) (lf 1946296333)) (node (lf 100617327796375) (lf 1117005965339246644) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 909817289648668684) (lf 6241869853) (lf 6241869853)) (lf 1056863)) (node (node (lf 14429642887) (lf 8265069165716397735952) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 1564684) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 990873288056537108) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 6509830173) (lf 1135026961187029016) (lf 6509830173) (lf 6509830173)) (node (lf 7315628101) (lf 846770194809847850) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 12617023548) (lf 8389533805) (lf 8389533805)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 927831143905607708) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 819749693805723692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134705007206611) (lf 738665112927502344) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 936859780415881290) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 963872585778118714) (lf 1187857) (lf 1187857)) (node (lf 434201) (lf 954863182198407222) (lf 434201) (lf 434201)) (node (lf 123709890928797) (lf 884748) (lf 123709890928797) (lf 123709890928797)) (lf 1958111)) (node (node (lf 10537361547) (lf 1134999473395925016) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 134155384815628) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 765702101170208804) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 1466531) (lf 6862963500321660567580) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 1564780) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 115462009143366) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 1134999476013858856) (lf 13356032135) (lf 13356032135)) (node (lf 63225878437907) (lf 1116987273641525292) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101255893) (lf 134149546344456) (lf 15101255893) (lf 15101255893)) (lf 16980599027)) (node (node (lf 5570207763) (lf 1135020368882270286) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 105012487356424) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 936859778536783884) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 103914386186389) (lf 136347495284760) (lf 103914386186389) (lf 103914386186389)) (node (lf 12101532530700077023300) (lf 1004393987374891044) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642313) (lf 1044925280483311652) (lf 66528037642313) (lf 66528037642313)) (lf 3293509)) (node (node (lf 819747502366670982) (lf 8265096193911231774748) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62127843434513) (lf 12818677828) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 14093746258) (lf 7852679219) (lf 7852679219)) (lf 3408255))) (node (node (node (lf 92368171745412) (lf 1135001675037114412) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987412517) (lf 1008906378532012084) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 936823496532164616) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792886373586534460)) (node (node (lf 46732801187861) (lf 1116971880478343184) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 1004417075240370184) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 9932668948) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 1319063) (lf 1080963973643681816) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1098983323445657636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 127554758180906) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539279)) (node (node (lf 128104447402149) (lf 954855485616848936) (lf 128104447402149) (lf 128104447402149)) (node (lf 123159329751184) (lf 114362027966544) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528306159701) (lf 8117477222917199183932) (lf 66528306159701) (lf 66528306159701)) (lf 107212047974416)))) (node (node (node (node (lf 7158066364012550996100) (lf 117660831105048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 9150539916047970631720) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 666607516205088776) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 120953527566404) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 123156241842228) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 1117009263874179124) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 11408850956) (lf 6510321693) (lf 6510321693)) (lf 2105595)) (node (node (lf 1677910025) (lf 819740897712504856) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 14965833740) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8560181044298291658772) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 6509830161) (lf 1117024657037197336) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285802479684) (lf 122606955888682) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389500973) (lf 127555966140476) (lf 8389500973) (lf 8389500973)) (lf 3260771))) (node (node (node (lf 1543577607) (lf 1134996726765027356) (lf 1543577607) (lf 1543577607)) (node (lf 11611226276) (lf 954857684640104492) (lf 11611226276) (lf 11611226276)) (node (lf 16443416725) (lf 765686708007419912) (lf 16443416725) (lf 16443416725)) (node (lf 16712130793) (lf 1098992666073202768) (lf 16712130793) (lf 16712130793))) (node (node (lf 10035389081661512728588) (lf 113262784528456) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 335897) (lf 9150593966940080570422) (lf 335897) (lf 335897)) (node (lf 1008927827197329564) (lf 103358656905228) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2105473)) (node (node (lf 14698111123) (lf 94562832187416) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 12819005460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 11006410788) (lf 6912794663) (lf 6912794663)) (lf 3391803)) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 8781650092566125265038) (lf 891817741525762098) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323242064) (lf 134153707094086) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277173))) (node (node (node (lf 13745036271621) (lf 837764099630121004) (lf 13745036271621) (lf 13745036271621)) (node (lf 133602945163411) (lf 9150548925446248644652) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 945830694041976840) (lf 136354475983060) (lf 136354475983060)) (lf 16846315739)) (node (node (lf 12013707411) (lf 1008926174237950042) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 860277697908342792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 990906273405468684) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162371)) (node (node (lf 121508719730837) (lf 4832264216) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 1004400584444756004) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 891802893421166628) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293511)) (node (node (lf 1035927981061849222) (lf 6862963506918730334248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096337) (lf 1004417079401119814) (lf 7584096337) (lf 7584096337)) (node (lf 7718199347) (lf 134155183489116) (lf 7718199347) (lf 7718199347)) (lf 89619861536784))) (node (node (node (lf 2885787659) (lf 13086818350) (lf 2885787659) (lf 2885787659)) (node (lf 7852236853) (lf 1008908577555300404) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029675210) (lf 738671705165299724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224719069)) (node (node (lf 117108525670547) (lf 7600815242275805528080) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399599773) (lf 1004423672310235144) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876131) (lf 120956211920916) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 1269911) (lf 123151745351704) (lf 1269911) (lf 1269911)) (node (lf 6241738821) (lf 1004400584578973734) (lf 6241738821) (lf 6241738821)) (node (lf 1117024664621449384) (lf 891806189405896746) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359063)) (node (node (lf 127554691580068) (lf 1134999473396023336) (lf 127554691580068) (lf 127554691580068)) (node (lf 131956429430928) (lf 120959097733212) (lf 131956429430928) (lf 131956429430928)) (node (lf 112434528969722038816768052) (lf 936857579513495620) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1008895936393117712))))))
set_option maxRecDepth 524288 in
private def p21734 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9e26783a6875b133c1d644078636101a26ec4c909b9136626484d889b7132426d4ee983423ba2772c30f1dc9042e269810a9da707d47694ecf83663b3a76ac1b51da93b361878ecc810716140414e95863e3a5274cc5f11d3139de0db8e76820b06c40824e5f8966397a0e4c1b10391070e0d881c2838b06c40e243c189ae0f02109c1b50425085e0da8216842b06d410a447f89a611fa1bbc31f06ed0dc618f837086df0c7c1b743bb89ae0eea1dcc4d707710efe26b83be85370c4414d429f86220a7a150c31105410b9618782e485bf0c3c16f41dd836607720ecc1b303b1077e0d981de843306d410c4263836e098a133c1b704cd105e190841683af06cc0eb433f863a0cfa22ac4d508a90a661888298853b0c4414e426b836e09aa132c1b704c909a60db8268843706d410d433d863a0cf219cc31d06710cee18e833a86e70c7c1b94375863e0dd220ac3210829121e26984868907134c241448189a61202242c4d3090913ae26884ea86830c741a044118642104275fc1b51d7d3bf62978d5a9d0706dc7414e79862239e274ec0d504b23a7407e4efb819e013c0ed47078f8e1c1a755c0fd1d560c9277cc5030c253bde1048a808f071e5c3c14ef582720582779c1d703b2000c27b81c89de317fc19287570f813bbe21e807a9ddb1c043e0454f8a9e151c324434180ae15441a04325862e0c92775c00b09fa071a774c4c90d9e13726ceccff1b3a05246594d9f8282367a773c4f7038d38662128e189daf068476b4ee58cba0b7a270c4c909c13b8e2a3857a9dc316b42d585129dbf0b0416182af125901c6025803700e133761c0839b19b939066958e210846390276ec6a10d521a1a501c317006603ec755832492f3280c4bc4edb826e058276cc6d30d1137666d98d050846376276bc4c90d9e137474683129dab0c7c2c7851285c30c3c1704ed38072012c0384a03857e0ab4501497992f20aac49a4ed189aa13442314ecf80960772208c4d309aa1042647c54f0a961af212cc1af04b1104e1188c8e81c30c8407084129d9b19741704e878da63a1a765c32108253b2629a80430ac601ac3d486ed8f161bb26e4c31d0a8a0cf21d2cdbf1b920e946e94ec78366151c0ec4ec581420942171c30f05c53b0e187865d05c53b0609c81669d7f163c04682189d7b12e41ff4ebb834603320e5c1b10a5e072a66ccc9f1952089c65b4cc78a36158a105c1ad00fe082a1bfccc706fe332c1c08ce486ff331c66c837f199d3ae61a9851b06493ade0d8829d03bd33661c28cc799b633641cb8cc694f7396475b82ad058629ea75bce5912d20abc4ad4eb5861e178c2f382e49d670c3c2f185e705bd020e0d6808304151d5e3c587569d6314bc30947018f161c02757c6851d5b10ec30a4eab8eb21c0e3a087029d531694050824e9d4f1b043268597092a19d42df8ea58f9a1f3c3d84ea38d860684750c2f906253a7e2d285990b7d3a7606886fc9d37338436886bc8e6f0c7426b84d5068103463e48736819703440bc80ca9ab706c401d81c88a47356c29385231c4d356e6ac851f1ab53a6607584168dd71bac3a94e978a5a071a12fc01f1cc2097c14e4e95827604dc1b84e9389aa045c00f813503213a463a1872d8faa1cb271bc78f0e131f3c3844ce18cb2195c2894cd78b0e16d20e3c1b1038d076e0d981da9993335c70a8cc91c11335e66b83830702338266bce370736335a63bc58b06e60dbc00b865f0a2531c662e8c77070231c2747c46f08e20e240b780be9c7b196c259868c99930e241c08cc89c23384470a839919c138461cb839d1991337e66f8e3d07363842746c74b0f2b1e5c3ca4e8b8caa04cc1654e89861e1994743c5ab0d793a16269830f0cce1af2741c5f101d6099a0b5c5e10a26189c30b416982d205d40b54e818a3a06ea3e5c7170dd71f2c37545f983521c543a887a503760c942fc85629cff1b4c3434e7d83e2392a73dc2d503211b9637287bf0c0139e631a8119053906e601781ad044214a40dc4e778bde199c1344e75884a035c07e4e73832e05cc26e870d0faa1e32738c0fd1cdf1c6437fc7ad0dfd39b631d86410d7939ae2d785ca8217196c24141058a5a071203dc10b000e041203cc07b000601e2734c5751ca718fc32386bc81bb0c7c06e45cf81b6040a2e4c5c90d46173a06ec58f011a0dca06dc0dd01b60642348c7370f921ef2347c68f0d3e1a423afc1b71ca50ef626b83bc8eb71c843c5875e8dc31b843ad47238f921c8a3d3c53506611b8e37187a68ebb1b8c3ae471f8f921c7a733c1b1039539963c986f78f6e1bda731c1a302c5045e0898117003d398608a8111003d397e32d813b0905397605080c08c3701b4037801e8c2b186c27d86149cb70ae415182b51405396615c82a3056e25e272bcc9f045e35e2699cc8f1a9208a46994e55845e32e2729c0df0bce099a728c17702fe059a727c39b1bdd39360bc818102cd392e0d481b89a9f06cc281825d03bd35366a78d4d1aa209bc6f44d9f8d4e1a7c10682e29a9f09fc136827b1a9d353613982831a9916ee6d085bb1b3d245663f891715960f8448a491787b20f741e2891690530adc15c882898ff0f6c1ef83c91585307602780530321008e7258c1d0046009c63f4c1d9c9630740168c0a9c9700940158031181939261188227193d391e113822d1a65) (ReplayFast.packedGroup 6 0x12743a3c1a10e8d382632e8f46890b02541f4411d890a3a3c55686d5023a3ccc7a08ab0823b12147048e8f155a1b540d3811d1ebe2ac208ec11d148e12147048e8f155a1b5454681a70b363c2427584b5153e0c8c70a4f099c123a3c556811d148e166c4e582e707de2a5c2d186cd1eb13a3e7a78f089c1324347aa8e8f156212147048aad13960474523890d012a064c1738cb107da2a5c05180bf0de61bdc3b68749060e0c4c32e86951e8f0eac1af8361155212ac7ab4e8f823a291c2cd8e8e9c1324341f08f088d2f1c743ac43e98142082405f8ea90e5a1bca08ec48507d21b4c08e890d0d2e2ab40d383f309d6172c54684b5095616ac2d78f41153e2aa41b78a97154b0c8c1b08e088d2f12141f486d31e823c2208ec48507d21b4c7a0811c8cab19541b08472823b121455289cb06022a04094819505ce025c11a80bf0d2e1bcc37a86e70e12054408e8968954b028453643e995622a341ed83e91eba2ab424286d5151a069c55284eb096a3d2c54f4aa585ce0fa44e58f5d155a2a3455883ef152e3d1c2528a9f08ae2a9419485a30d9a3cbc7ac874b070a1dd41d34f479eba2ab41f489cb090a2a3455883011e8d3d8e730829e9e8f0fbc54b85a30d9a2a04094819505ce3cbc7ac874b0eea1c2c0a9815507120e9c1948aa512d203cc7a34f5d95621a64784cf2913953b2605483ac8e8f0b9c78b43e99562272c2428301150204a40ca82e7121a3cbc3a5870b1eba1d1c1f48a8c8e8f272c797874b0df21d1c38381951d923c227aec4891ec53c264e58dcd12d23d7406180c102963c22764cf2f0e961be40ca8ec91ed32a347b3c06312d11216242830c9e87199c243469987ca2a32242c699155a3d3c34c8f4315623d9c1858a6d1ed23b7c5468485152e16bc05780cd02ee29ec7b586a10b953dae14f829d059e032c0fa823e9ed30f0c1f88a8d152e12164e58ab5155a12840cb86c309be1e343b685a901520eac1d6835f06c20ca45548aa50cce051424384850812131a7b3c9cb156a1a6455686c3032e0b9c48683e11ecd3d8e04b81549e87272c55a8699155a1b0c17383df0b2e3d6c5364f158b463c5234cc69913962ad47a182e70d8a06547b1890d1ecf025c5368f65814208d61898235017d3d8e36d81a71ebf0fcc2e585ab0b5e3d7a7b0c0ad019d3d7e06680ab06e633227aec06315193d6e2d28f588d331a645584e8f9396291c04d8cb68d332ad42cb86c11396129c7a182e71e5e3d643a286991d1d3d667978f0d0b7d1f462cb86c1094e04ac32683610cea1f442394f57828a12127aac3dd15193d0e7998f4315613d4e1e180cd015e2a5c1e28a8c859b04cc32a82cc9ea337442e582230b5608546ba4f4f87b22a327a6c04b03b53d2e1918da89e93151c0ed4f4788ae2a7a7a2c1a5097213aa7a1c6db1e830f0c54683c51cd62a5a79fc13b09093cf62d183aa9e77154419f4f398256126479bc64d08e53cd63dd874d1e3e1ca23e8c7410fa13cce1ed8a8c9e0f3c1c2df4f31828a199c24244d9893a1362797c1950e513cb678e874b1e571e542704f2985ce3c9e0cb849f1e2d1ca63668312846b1be43a5423383421b3c18987450e5208cc11a839d072a3c5a792ca8d03423c8e36783130e961e541ec84e09e4313542048e5e9e3f066c4b44f1d8d9e0c4a78dc03903913c6626f87950e653c5e36783131d1a137a78ac0a307553c4e295857a9e230e346554e3782aa38dc26f4f0f8b460ca41d64f0d8e9a1eea785c0391d013c260b881249e0f3c042704f0586c20ca47144ec987863b22781c74f14d93c063ca87b89dff1db43794edf93fa0afc4b44ec9812e030a75cc5a904a13a9675286749d3f1eb43c74e8f8f5a19d2388c7570e213a1e01d8e818a5a0722739c13b1551397602380490321384600087109aef05cc3d04cdf817e16fc37d87ba98ef16bc1df4c3d8a4a3bc24bcc03903851f6e2108cf68fb3304462a822918791f5e65a8de1045235da3eac0eb0be209a23e9c6730a3e19d23e7c4cb1d1d17e629285f884bf0c4412f47cd899239ca3e4c34d1d911f1e3608e9e8f8b384466f47b780523ae2209c6591d0d08b611684128f4f3b7c4bc479786321e9a3c5c1a91d011e2618f8c768e9f067472e44df8992137a199c319066507460d581d0837706a40dd41bd835206f2202c31b08090cc618c833088e7132c23943ab899e0eaa237c4cb08dd1c363a7870c8e9b1d3c3a647358e9e1cd237dc74f0df505ce3cb81728e171e5c385476b8f2e1daa3bac7970ee91d063cb87888df31e5c37c471d8e821c72377c7410ddd1cee3a0873a80031e2c000477b8f161dea3dac7b70f691dce3db87728ecf1edc3b347318f6e1cc2395c7b70e551e063e387808ecb1f1c3b247ad8f9e1f323c3c7cf0f0d1df63e7877c8ed31f3c3b4473f8f9e1cfa394c7cf0e511e7e3ea879e8dcf1f5437347858faa1e123bfc7d50efd1db63ea876c8e7b1f5439e46238f5a188a3dfc7ad0f7d1e6e3e4879a8dbf1f2436f47798f921de234ec7d90d391e8e3eb869c8f431f6c34e479f8fa61a72311c7c50c4513d63cf84f48f3b1e7427a479b8f3613d2389c7a309e91c463d084f482e71c440b9470f8e1e05ca386c71302e51b9e386817280031b9c00046df8dbe0002238c4cb08e111262668448888f1334223444b899a112a1d4c4cf0751)) (q (ReplayFast.packedGroup 6 0x2aa410384b302762ad417783e915010936113817107e62ab404986cf07e22a5c24f84df1e2e1e3417d82ed0e5a1db455a8a8114da02a43e9876b1552081c0a28ec282e33c7c536822702e20fbc54b832b049a3b7a195c0a915621b342d18093148e166c19585bf156a1ee43d787750e5a1672126c22702e20fbc54b80a915621b340d380931156229c12684f513961a747268167019204d609a81370c3513d6113817107de2a5c0548ab10b463cbc27a82ed156a2a0470487770e6a2292126c0a90e861cb429d876a82e32ab40d08ab1155a09344e586cb02e2291c2cd8f09044e068c3dc87950c46137a0b8c22715622ab412689cb0346188c0b88a6c915304d409b801e82e31b2c26f87930f6a1e4438382270346024c45588a70b4a22a404f81710192170402d8a8d0ab627f44b4812501de058476d81350c35188e04986229153169436584df0f1a1cb4452424d8d96127c26f8f170f1a1e4c17682f70e5a1ed45408a4714da1b2c11380931156229c2d285c10aaa229404f80a9152e135c546855b13fa09044548207018e09340e6820291530c3c064824100de083453d861b1cc204f40c848a5812614ec12746238912122c31140e18bca03823e7c29704cd1dbe0498ec102ce2a04093813b15521f4c32a86fb8f0e1dba34ec5a5095a12e45548ab50fa6165c3b687af0b7d176609c8ec28b3b16a43b58e091ded15a636282f9075114f621f810686570be46d0423389723b02113c569044e0fb454b8a8d0466069448680930656059c29e8e9506fd0cae0ce84b9156a0cac536453d834a059c74a86f486571b142d480a3099e22a44528489095a12dc5548a9f0c9a1f4c1b083230ede1ddc3b987690f0e1bec39a869d073e1f3c762828f0a7a17642ca859d08020caa3a0c76d0755089e486819d044d1a66049849d09162ad455486d31c7915a62b48aad04662c6434c8aa514d91a6634c8cb3093a2ad22b4c90d0ad21d02748c2091ae515a62b48a6c9d1f0e0c6d8456987fe08cc04988ab114e2a940b48e8f156a1b4c347868d048a3bf429786ab19c215a42e34e8f921a2ab4367819d1ce7127426f87930dee3da47814dc38c5a1af2552c90d033a028455686cf0912137c3c986f701823da448647d386c21eee2d483aa8bd717ac35e476b8b52093a34cc09319661a640b447418132291a384c03b1ccd1a6624d848b153e2aa421a8e5e8b4f158c3718716844f243453680a115621b342d38a470d3202fc2378f650de6089c3968ea88d33026448645a7846629b41ff81a50126169c55a86d50972059c76081370d311bd637a8399070e369a37acdad0706370a34cc2410d1a163410d45a79562024c36685a5121a165c2df85a70f5d174e36585a50ba6291c34c85bf0f5e1eec396874d1d52089478e4699846208a478e8e911d51174e36580930ba61382311ce7302cd174e3c685a78e5a3aa429dc207048114e632d84ab0d1911be05085a519bd08ce11989cb121a11bc55883ed152e243405180931396025c0c980bf0de61bd437b876d0e121d2429d8a8105da14e4189869507560e146d0453b8326028c04b80bf0dee1d2427a8ab50de61db470485a914d914e609482ed02a913d617d86c5062511be04b846f14d911c677f80be88df024c36681930b4a3d9408e82f705da0bec37986f9148e2a0455a872d0f72197436a8ea91d8a17043468689040e07a425a8eb3047a27f40e0861686b71e443b2835a8467272c556849f121a025c11943e98cce0b8a119c1930d9e137c3c986f714da047605080be8127047404981a31ea6047404981a307d211bc27a8233155a1b6c275423388de04741f482e708e2291c29c8ab506061b4c5408a6d04123d44119453989ea11bc24e8dcc88e311bc08e809305ce22a4452830505fe3aec55a8a81013e02bc24e864f14da2a5c54689690b5211c227ac46f023a024c0d182e70912033405580af12d2066c27a8f17155913d654b8a8d095a12dc5548371154a2a7a238c6c5099e066c270878d0f1e1db43cf87ad075a0eac29d86730fa60ca41b185d3055a0caa237c3e901260b9c1f98f251559100e0d086cf09c10cae31184f4812724347aa890d07d2047417386990db606940ce809309d63d1424484ad02be12dc7578ab515522a7c362864d0656291c2cf83130cea1eb43a2432b8c9a1b140ce811d05ce0bfc540813319f60c4c6e984250e961d042384093833a0fa408e83ed152e028c049832b0d2a1b1455a8305148e026405f86f30eda0eac1af83611552196c79f432b85ce0fa41f68a97151a067419583128753067404c823486571d2c37c80a3033a3d9c060409387d20fb454b8a8d033a047417388a9114a122425c84ad096e2ad45548a9f0d8a0c4c19183610c9a028c3a587450e821dd43b587ad08e611bc1d583a907421f4c098812f0806169c29c832b0126384234ccaad05ce3c921f4cab11e660fa4486811d0d322ac417386cd1d1e0c1436a8a471e8a166c1f78a970b463cd2747cab10d9a0b9c55a85971d1e3cd679a85be9d1f2ac455a859707d2243434c85a3152e0fbc6e843e9956204747478303060a2a04523819d01320fa45364e8f833a0b9c5588729156a165c3a487b50d823c2234ccab1023a0b9c55686cb0d323a3c1828a4703421ca43a487b50b363c262df85a514d93a3e55a8aad1c2b) (q (ReplayFast.packedGroup 6 0x6bc18b804303e21ba419986e10f360c94198842708420e8c1b18bff17f22fcc23a8f24837316e45ad85d7061e0c442b081e103e2075c0ec8e9f03720034280858304362b8a224c0270b720c5c79a858516ce2efc5f481a9006a3bb42c98be103c2175421081bb0e2a1c6c38c87570f7e1edc30084490b2a1e6a2c2c34517423bb42c981e10b0a2dcc5fc8035084216740dd45858b26078477683450a6a0c5c18783110ac22dac2ea84210b0a077c280850304d6005406f821b16722d6401981ad0b061c441924585868a0c5c1878311007a0034007804b04d62b7c28487b704361d445ac81ad0b09164e187831103ae076400789128ac300d40d483450a6a0c5c0dd85f90e361c5c3ab86e3064a3bdc2b085f70b261e6a013c0270eb91e2e021812100d51d765d08713861e0c4413282630a06003c0ef4027804e176e5e985b998060e6c59640e189c60ffa013c02701c22e9c79a8311006a11c45808c0717d23a7c025834503c2077c13784f70a061e2c38d87170eae1b8c1928ef7083218dc30b447187362c5a0dcc381006a0c5c22481af0f3a1c4c3ae871d08e207840dc44719e6a0c440eb81d91d3e00f4006850115de2bcc1b9834507461e5a224cf35062214cc29a81df00962bba013c02703e20382013c5db004e0fe679a8baa804f009c070cb6316e60e6c58540278a6a0d3402183191e6a1ae40c6802701c22b545eb847108921c5438d871717321b8437686e30f421e5c0348561078202dc2db83d707f22f2a238ce4b045e2c72199c0270eb21c740dcc26f0f1503860138535069a010c18c80e10f6e1d443ac87530dc21bbc38e86e30f2e01ac0348e4b0ac2158c0cc83cb01460264363859b0b46337a070c0270bba03841c6839b070206e47258223162506e629a834d00861c5438d87170dc21bb4371879700d601a42b08199014616e423840e18832009c29a834d00862e7437486e10f2e0ccc22281b90e361c5c37686e300d2158c1e5863717ee118c2718bff0852106c5a780e117f106e60dc8b308dd3009c29a834d00861ba438a87a500d61e2c15e85628bbb17743d08bf307062cc23d0c30f0f07163c046821a8bbb0e6c1c085dd011a2c8a2eec30f0436163c5d745db97b6301c1cd8b34889314d402181af0b06088c72587150e361c5c370879b0dda1b8c3cb83330bbe17742ed806b0ac2158c2d184490d8e1e0c3d045858a6a0c64370879b0f2e16142c183a306e62fca561c5830f35245e28083729227140c13545a78a3a169c3c549119222245c56183cb12253cd61888f338aa2015c0ef4e6f80620a040908e6e9e4b0c441b783710a0200340ef4f1f875e037278ec04d067d3c6627184609ddb0c3c18880eb0be209aa5c7c4e308d1293e1568a4e81a3175c06a80d1055e0ab45c1c0fb1dda17fa541c2ed15052c3e5c78b8307362c3a78bc015020d3c2629586169e07270417789cc9cdf03ec737878a9dff0d3429a804306653bde1a28535198d3b7e1888a7394e60ab44af4edb8c6e29ea0dec1bd0bfe1ce63df871881a3096439c80d10e021ef407d82c30bfd3b0615582ad12553ace31c80929d5300e429781c89d3f0c4402581d698ef0fc463b4e738c9e1e7a11ac6cd033a08d234bc6971c953936281833d081b103422a4e0988020d842488e389ba71b5c2b985c68bd717bc2f546758c9e19d26e6c6db034e0fcc27547bb81521eea6a7c6a10d62171a453c19f0146229c27047cb80d61f2c0dd4cfb828a199c24146738d8619ca55ac0ab015a007a558c6cf033e0f9c2704449821e187c2244aad9b760d1c6d74aa983da351a518c557146103a608c845481cb03a40728190954b253c2cb894a953f167c2cd89a0952f00140068076951b15bc2e44a81861e04e40c84a6d82720b8a3e7cd4f0f9d291e69e8ca9044235ca166c2eb04120b32395c3130e7e1d122ecc3030bb11c9e0d08f1c846f082417582370e4e1cac3968749049e1a541894911878e0f841ec89108aff04e476643e983261b0404b83e88afb15f427b857e93fb01040e849cb8b1a08624b4c64d0ce9243613b8c56915700dc03948a7875622963b987928eef037c131467389ba3a7c339448186420c7c240476f801e040a386c10f0e1a1dda2e9c13f03210b2e0ed829e825b04b416540938ba62ac43b78aad0db63d04049476f9e9e024a39ac0db020d1a7601b8e5d003d174e7998092844f04ec256816682e3068478b4093844e174c0d18171012622ac4538ebb0196060405580ad02c200dc00f80ff153e05c47a58a8c8ba7174c4e581711962053c0a48cfb02e23bbc6e6469989f2142430b466f8a5e0712311c1c3038a001427c82168657083419545d382e2024c6cd447188e20eaa126c7870f1d055618981550e161d2a113c90d044e09322cec697064909360b88a47013232c2113c90d049a089a237c1fb0b910fa62cb846e849b05c41268aad07d213d636a8f4487d306940b880931b362ad41778a811d8212dc30a8dd30cde3742126ca6d0d9e05c4658819d012602842e98ab1049a1b4c2e582410b421aac103868d049e122478c424d833a1b3c7398ab4844f24340b889cb012e32c20b8c22702e20fcc55681a104990cae12d801e849b089c0b883f3155a1b3c12689cb0d32137c78b878d0e5a1db45368227034605c41f88a97012602a43e9876b0ede) (ReplayFast.packedGroup 6 0x1d8637787608e47057c03d41ad835a145c56146f180e22c6221bc0711611027621989fc80e301c404e839b1689082e21b89fc813b01c45b38b4a80e32b54038851b17b101c656a8b3516a201c45ba841717f62bcc5cf8adf013a134c26b836f0b0213e45ec802f04161d44192839908423004604844115e9082e0d6820b043a1c22038cb3515aa2dac5b88b51013a01c420b8bfa813b135426b85370a6a2bba038c07115e62da428e81a909a6135c105858106dd01c603f8af316d200b428e84d309ae1bc438a8e4b16ba07840f28b03172200dc03880b7013a051c1b880150205082e18d87230f36082c2ef85d5058a2f0c5918c0895bf2b7c5f5834517b12dc61cd8ba896d72cd45798b9496d308bc1108b9e96970e6c1ce8bd0966b2cd45a58b67887a2c125b1c15f097d2d7628e8e7c95df2fac1a08b908883057c26884d308822bba57bc353068a0d3c5ef8afd15ed2d6629b853516ae0d045b44b53868a0c925a5cb4b07122d425a7c4d509ae14dc29a8b3d06822d2259acb3507322d3a1d5c77507552d3e1c38bc8968f135426b85370a6a2e141a08bc6967f012c03b4b3989aa135c5c9834117dd2cd65f8838317a12cbe26a84d70a6e14d45c6834117cd2cb678085be9647179c06f8268963b14bc58dc0391ccd2c4e34284bc8663011429f833095ab2b545ea4b0f8d6e1a9426884d70b8e0fd2585c41908c12c1e20c8b0589a213542304b018c92119a053c147014d1cde026873695fb135426b87b6882f135426984d706e20dbc00a8509082d2be6172830a95eb090456b4af389a6135c046858f06ed2bbe34284c095d3179c1344ae58d0a130a053c66b0985029605280a70dbd2b8e26a84d312252b7e26a84d309ae0ce419d8501001a0dda56dc4d109aa119a3b5c0a90ed52b5e01d81ca95732ae426f4ad5965e0e6c6024ab99e021702069c4d509a6034c06b80d5164e2c6c2f88416947318dc23149fd8bca1042489c3211d31243e14381ba8f9718dc23347c996420d0458847b7809a0cea37ac667028a0b8a1bfc6f506fd1eae0d981b103fd1e7602b8f3a8f2f0884622447f8cb611fa3aec50103b51c5e2c783748e270c14122471189c60fd2375c4bd0276131a374c4bd098e1b8609d84868bf311a431484608bef14dc4fe45db8c6a03a22dcc00d06e505560ca81548b3b28e417689b48b2b04841a98a028b27138c0664585884217fa1b2c6390bfd075e1a28baa831317947654027961e0c440138ec703ee07e40c4803d06ca075c01a802915bd075e1888ec703ee2d6c0eb826f0eb90fe615682c31571075e29483111d8e07840dd871b0eae0c442a381df001e000c76381f903ae14f458241d78622151c0ef800f00063cd41fc8bed068e075c19243f98622151c0ef800f000614f21b2c03d03120c442a381df001e000c29e8bda8123142410d403d831200f404843338c8a15d2048cbdb06220d9201ec3111d8e07e42a381df001e00f40f08f3507f202441b28b52812300d4294828103761c6c38086ed0eae0ccc192859301f6035406b858501222ba22c9c12115de2c141a1864515ea2c041cb8afd08762e3a2c2c30f06223bb413585e717f90cce29482810b0a0c8c199458586220d9458243f986223b1c0fb8b7706cb191453d41898622151c0ef803d1d8e07840fc81f71e6a0d945d3852503122d9c56f8b39068e00a4090842d07f206be375832483131494141803503761c6c38c87570f7e06bc0c48121168e0d1c76f41898a4a062435a8aef15b610b42c2832506862bd4271859308aa2be423385d50c6e17fa2c9cadb1dda034457441af8a4a00d414181bb0e361bb404881ae86cb2e9c188854703be003c0018ec703c207e40fb8f3506ca075c29285850052164c19287590e3a2d6c14181ba8b270d1c5f2839717d1161657e839716010d96188854703be003c01e80031d8e07840fc81f71e6a075c5ad818d02f603242928311050600d40dd871b0dda1d5c19281af0122018c21e82ad121d075e20c8106812301ac1a38baa804f2c3c01381b306223bcc2c28ba7012206be56b839b1601024679a8bab0e262e845d385930b0a176c0f0859503ae06bc0148f350b721674192809106c9167629a83110ea61b8c2ce43658622106476d80430a6a00a418b83111dee1f243d281210dc22c1c19881070746034c00a800f0dbe077c1b2850106e62c8a048c5351e6a16e418880910b3b3b6c6634091808600a418b87a50f521bb43ab83f900d20c94090809108322cfc36f80d3020d075e1888003037e075a2cac5db174e3cd42c285b90b2a17e42fb86a706221ad40e5859c8bef00a479a85850b7217dc0f0803b167e1e2c5d545f78622075c00185f68bf3161457245f786223b9c0ec45b9868a0d4c57745958b721bbc3d583111db616540f08311198e14cc0ef80031ccd16e635383110d6a14bc2cec64914f5165618881d70006071a2c9c59317a6148460145938a2e146c5eb458583ea3a7a013c0270b0a147428d8b628b0b2f4c2948b70804f009c58745618096077a224cec113dd0fe6021806a86c719247594333806204840f687ca83e3142430941b98006003c0834027804e06e438981f104e62d720f8c71304ee2e820dccba7004e11241fc85b903722dcc01a81f116023a7c0f081bb0c721c5c3718ef683e300d41a285350bae)))) (q (q (ReplayFast.packedGroup 6 0x26ee07a89ba965f0ec406e4b23809a372258ccb1905720adc4cf4b1981260b0c4b34b0b8b3e2aca583ca45056e252a580ccc1070232fa57fcafb1aaa0e246494afb87360e0464b4aeb95d637ca57ac00d00e505d60ba818101912bc67138e3b0706339a577c0e304cd2bae66183831bf12b9e0d1816095cb013419e4ae18076070a56fc1a3019103e606a80f881a30a14068425f8a1e097a1b2c51906c9229e1ea88a68f9f014c3e743e987c60fa2561c6cd1eb52ade0ce8f64856300c415847d381521f4a32ac1330ca92aa61e78f0e8dc7045437140e98c6a03a22fbc1eb0bed1036316840c844f0694113475980721d6251cc0af18ed27f62698e5e93130c244c2c30d103b04e417247cb88ea0dd2084c03b02be04223e4c037020d1efe2a085430d791e2e26f88a507591d660fd8e968eab04ec24147538d621aac2f98ee08ea3015419d473782fe05dc0b1471d801e044c72647038b0e0dda377c5490679014602881908dc7074c14f45fd83e62aa2056c1a3015a06421aac3550bfa1bbc1a686e28bfb0d542fe8c5d0692318a1aac7030dde0d5437147038bfa31621aac6ef06aa37fa371c6e31c251bbe1a88353068e38b2371c3550696380a2fec5fd18ea0d1463445fd869e0d0c63545d383f63c2a2cac5eb04d1159626b80af0321158e0d9831d0aa23382074c43301d113ce40e881f0a2513c62788397070237da278cdf1070a37ba23cc58f011a12cc1ba44118b62144a1a0c5990d8216fa15dc08b08f20dd20ddc6a30d561a1a0d7c4d30ba506b60d383f3019903f615782ad133503e62eb8258813b179c309406b806239c40dd403f97520d042aa851b068a027401f80f903de01ac5b08b0d00e200ac0a48b0701ae09f4755406b83e60d041a2851b035a15543788b070066035c03540f9807e02741a083450a3606b42aa80f90de22c1c01980d7035e01ae19287590e0601ac57580fd15b103e601f809d01f20d041a2851b160e00cc06b83250eb21c0c38e82b116c22c3407ec27d09e503e62aa8410807f155420880fd057602741a083450a3600fc583803301ae0c943ac87530e061c7437182b10ac6159407c441189a213545778436835f00a41a083450a362c1c0d7878a81fb0aec04e8341068a146c0d6803f0aaa1bc40358b070066035c19287590ea61c0c37786e30f16158c56c86371d5e13c40a580f981f20af407e42bb835a07cc20881ef013a0d041a2851b0aaa2c34038802b160e035c19287590e06159407c82bb01f9159626884d3028e2b94586814b16dd13ce0a480fc813b0274593855500e200ac1a083450a362c1c19287590e3a1bbc0d684f303de07cc5b6806b15f513ce015878b15f60ac40358b6c882301ac57342b1850206ea0d6c555035a01c458841ad86822c1c2b28b850a360d1439b8411172606b42e882b1140613cc31b86170a5e0a045ab44f38aca2e1428d8b0706820d141588a030e6e155427983250ea61b8c77b818b0d660a7c1528ab685631cdc5838341170a0d142aa84f30a360c943a986e303161acc2ca8ed10c6e3bdc14f82b114e9165639b8b0706822e141a2855509e6146c19287530dc63b4431b82bb1ded06b65838341170a0d142aa84f30a360c943a881ad17120e045c844118e6e2c1c1a08b85068a1554279851b064a1d543df84111716134426a85d50b2a19ac51c85fc8b2b1cdc26884d3097a16545c64737972210445c58b0706822e141a2855509e6146c19287510b2a2e3421d8b930baa06b41c08b88835b0d0418c803f15e62dec0d68b908b2b2e441ce8b1088232c1c1a08555170a146c2798345170a135426983211d322dfc268841108662e4c13c85d70f963bc2208cb8509aa134c1908e9916fe134422f89fd082218dc5c985d104f23bc22b2c4d509a6035c06a8b8b12262dfa279c0330de113c657f80250f150d0626b84d5175a0d045be44ef850a3aca276c39b17d5029621285fe807f14cc29b8535007e2b8439b87c90a6e14d401f8ae10b2a2e1c1408ac300d60a1459c406b83ea3aa201fc7c90a6a14dc56f8b39168e0d4c01484ed09de048401f8419087610cc1928b2f15ea1d443ac80d70ef21c0c203849701f100fe09085350a6e2b7c59c81f3168e0d4c01484ed09e213cc26884d309ae27f47688af50c6e108c06b8325131626144c487510eb21d4c05287030dde1b8c07c806b0aca04ac247803f0d961f323e4c5350a6e155403887c895bf16542aa82850de11ce601c8b3e8dfb1ce40dd45958a6e14d426884d515e22b8c37e8ae115be2bd406b859495eb135426b8b8b06822f8a56fc55515be10da37ec6a509a21354359855516022bc456f8b4f15c614d457e8be316162bd406b85370a6a134426a846708c2182c21d8b2f0dfa03f40a587c88dfb13bc37e8779080e122c24a8aae9617108c5a34af580662d1a578c5370a6a2bc45c3818b0d660a742998af515862c2c0fa8ece96172b7c5a785350a6e2bc45e080d509a21354570859588c213b420c8595168d2bc62998af095eb14cc57885370a6a07bc56f8b4f03161acc14e84d109aa2f0406a8af515c22c2c7374af58a6e14d45c385330ac12bc626a84d706712b8626a84d715e20d045704adf89a2135456f8aef887e118256fc5550d4a134426a86b316011f2626a84d70f912b0e26a84d716b109be137827b1775) (q (ReplayFast.packedGroup 6 0x351a2a5c54b16e5336e5f3829e8ddf0ed43774cc9857e0b044c7437b99920de61bd83789947069c2754ca1800e003c03b4c939a6630b472b8221196d3246648822f045234da648cca30446324a60cce4718310df62c3836e86f30de41be838f1c190de6667837919b5306660c8c910446328260cc22f183134c6004801100ed31e602686ee8b27069c2c94acf87b60f641e28ace98cf012c61143518d561ac422a817f09050d3e1a8834f1bb1314e6298d05084e33da629c42b085236ca627c5c301951c3605484cf0fa604ac3864c4b8a960762596c6cb165930ee2c482409873152c2da4c2d9a66088c72b4c19845208c469a47978f2e08a41178c2c982b30e43944ad1982a0d1460c455d86a60d1c71a455b8aba156c5684c399e1a1f6a61bc3991bb530ae0228e10985307b461c41f383e630a461a81e9185530a60f781e3187507ce0f981e703da34c2611c54b03b5303e0f285a6884b109460f8c23084230a2212c425085a108c63c442598ce109462f446388aa118a300cc5303de30ba1a8cdd9084a10b46d5434b8baa18021a1c3431b520d2c624434386a20d2c1a18c4a86a336d4627434b86960d446d24c0d9ba2088c6ba4aad955a314c625834518912ab6556834d06a63692527c2ed149d1e5e60782231819010e60d8797186d010602180411ad503ae2f880ea9b9f14842914db5868e36d26ddcdb11b7a0d1c62a4d25843e291a1bdc37b071a369a1a4cd25069236bc1a18dba9a4b36a46da83451b9d087e7238d79043e35225accd7304523682112c2251c9235e2527c12902a9273e5278b591299247e48f89ce98ff1b2c63f491f8586247a63fc3df0b363c1a565c5570b812afe63f8aca81fb03f455f82c312e9345e69284211a2d1f6e36685be869f1f6c67e434986920d3c6d24cd3868e334a710c6cb1e0d2cb659684da9c270684702c6cf1e59248e0d0819b032a248a4e7c9cf055a249a55fc0fd157d380e1828e3c9bff161c1d8836e9aaf1ae435b85890436355c042819097f312bc343470b833e1c2a4bbc9770ca90eae1d5874a8e17025c5fc41518e161dd40a84df7838209126f9c073040108ee0da81b1047537be3ea85da83a301140e84d61896a1a3265fc1a109c102ee05d84de81d703ac20a48f789561a1a479c8f3056e0ae447b48f381260b0c4794c7582ce10f40b04c039806119245fcc75078e0f6445f481f903232fc40b881f1e0a208248fc2af123d0ace0a082b29abb07d414f4d578112337a6aac11908cd346e1c18d1a9aa7179c13345f3815e0eea207c40f0be535360298c0699bf162410d4cc78a920ce259cc177167133063718a7a84bf1b8c12f48299052024c1618814997f205c1e2881893a30ba417982f513a1326611f824505fe086a64bc2c30572257a63ec1c10a6131ee0da81b1047d31de12082e1043531d646883c51191301e35c86ab0d6e1a8c6034c6f8b0e0dca635ce211c860d147184c69815e0fd2631c5e71d61317635c86b717ee2f4c73d4c5b8b12085a622c0890321301e64781de980b248c07b89648ea710ec2188752980712dc6e64be782ee2f9a5fec10d05411f36247812b0f992fe624f8e3697ef162410a4ac581e627da4eec3c71589102e258840a8e0f018c1ac4447855a27721acc329021e3b243b887070eca1e0409283590846111a452c3cd065213844528ec897e30f0c7954bef836606c40fe4bed833e0f542704b578dea12fa520c5030a1216d251eca3d06c229020a9cb4f16ae25320a8c15302a20e4c1c387ba936f0f1c3e9459d8b3a0bcc17489b697d7184c6a64be9853a0a6c08a81da97cf061c0664be5836606dc14d47a38d561a8c34447878f0e1e8a5f1c5410ae910462d984108817102c3aa4be1929e1f444a34bdf92920adc5214a4d855a29325edc94905862992525c2ad1495293e1618a4e97af2034407851290eb21cc43a851290df21b4437851297ab1dd45544b5d86460d624ddcb5d1ab9250e4dd893b128603dc48d46158d0a185226cc6c309b1042606f843d02112f4e04282168df7195437d87d28f1703d44d54677878e1e2a2fdc4a30bf619da5a7c2c3169d2f2e2338409881211a25dfcbbf127d2f0e15b89da97830fcc2e44bbf878a25025abc2c316ad102620485da975f3d3477d4ba18b5e2e825d6c4b31e7d2eae167821497430fdc2e449b9812e26e254ec119054128fe2438431098d276651f89d9139128fe07880f31539276607a89d8937728fc4dd89b4947f03c40798a3e8ec3010c77f876100d11a4e349844a973b068c2b24b998d9613825cac3291a1d2e361a9834d1aa52e2e05781a707de03325c4c0e703212e1e15b82ad146d2e166098c650712316a5bec119053d1c8e21e87229583003c0394a7998f6388c1a38e32933f1aac35183030d1902ee73280ba85a3039c16849778f0e1d12481c46908ce10c422a42b3827a186a153c2a7012629e41598966854f0a9c15e82a912ed0a9e56082a7133d23fe48188ff16f70f4c4804b779ab232641c18d60959b167c5664b7380ae076a5b8cc6f18fa0d146334b6f80aa114c19f42d185a209a25b6c461082a11525b5c04b00920a825b4c59714b12d761a38d5695eb001457a4b59855e24f25abc2b912752d3e15b80929697165c524444b8652112a5a3c093058624ea59cc18701912cd61a683531c09) (ReplayFast.packedGroup 6 0xc847044e0b89c60c7c24883610646382a5bbc4e316ed358636a8d609ebb1b4c2e34f5b87c21fda469c3cd07ca234a7acc4bb08853d5e18e831f1e8d3d562d288129ea70d1467b48d791ae0f944774f5180ee0d527a7c31d0b4a16a44518a39112d3a8e1dc88a29d1b2ab44494bf18d863a847468bec91b70684361831d1d460d245f8874a91af0f0c1e687fd11ad22962d488a490df12c4240437990023d3c475850f09fa142c282831f10de0de42b444cb899a132c46d4f4f81422222442c6db07e6172a43ec31d064221f42ed88849573155455c4f4d8d9e1b144754f4b87ea0ffc7a3c0af07811f0e36685c08e77198c2614585830a1af206cc5250bae036439d87c30b091df6315829a88eb11d43be4eb98a1e13f475c4f458a52392a0e8c53f03a13d0e3248f418d521a223f2c489094212343f24c7f8b4a31fa796c1a3003a0064285800b0bb23cb410b84bb020e3bd279fc48b0df53cb618181391ce11ff618e831f1e590ee618e831f0b5e0fb41dc44ab87de17ca23fc4ab08fd1f963f284810ff911fe18f832108fd3cee25684809e6b0c7418f85af07813cb62d783b8890304ec2404f2b863e3b025bbc32316ed238e251849111c52dde18e8b2d9c3a31841a68e0095ff13dc28185671ab12a0e1ef85971659274657f8b768efb1df44e88a829e4b0c2c1224f1d82b20dfa789c5e308293bd617f8ef49e1f0fc42e44f0b9926210a33ac2ef0ce93c1e05783f101992fce58b8ba707360e0c5f947b788b61eda782c6d10c92182c2304f0381160dda63cc58d05ae086a514ca9706e524962d78c78909f213c24d88508cef02a42d486768d2f14a434b40f793b2249407b896683e313e40f84a15942a0f545144b9986e20dea484c6030c12144a34bc0350d2e0c92478c1a7019911d617d877c877b11d4261435b815e02ac1b9422d80e600e40ff422b815e16bc1f883bc844b0f941ad8b9880cf0b9c1128cd880cb08b46a4822b196d0186030806511fa019c478406580ca018c494406193c22424030893e953b18d454e4d959b2a09d46824f0188ea03aa6bdcde5197208a46bd49b99372242277fc3af0ea1071e29781c68ebb1d741ba4efb801a076a77bc58b08ee0dd2779c3af00ad38fe28184fb0ae938c623b8e309c6f0e6c6c54e17875e0cf26f7c4750829370e1ef8ab8970737bc73c477d93a23c0a26fc4d51b85137606e8ec082cb175406b8b828187068c0b240bd817a05b4061442f89ba10bc3be878e82ab1b14095849902a911ce0518e36849b137c12684728e170f843854ce784f2352a671c5d3047d333e27b85030c3131161098085188912160c9848487271404284826917d10e3670b8ce719a20e34671439181d6176a12cc3930722333a06cc0d904b1385e70b838f073638fa70bce27072a385a778c5730b913bb62b585710a253b9e28384ff0ae90e2e1c6838a9c8b148428d85251c893b7e28384ff0aed3b6e28084f90ae92e26188811117123b26315829c9b0722a40b04d599dc2171a648cc911b0635641108cce9d830dec271837e9d77005400281029a8f1b5c2e5438b8f8a0e3c1c58ce4985719147894c0181b61f2247ac19b033a23d25e8cd471902053465446fd8dfa2f42595c1ab18552a2626a84d715111bf6595839b18010d2e29386fd06951b2e1ef86ca8c1b175420346058c1a18142894e718346059a544c545067104fe0a1813e93a714ac2ba42a985860aa24bfc9d312fe03c45444db581e22a6a4c9c4cb099a0b0c4c94d81898e33ea4b9c1450cce0b824b1c5451e3918462958610855325cc1548962827f04fc00f4d7f9ce2144a331c1451e85197e32f86630a2530fe04583748f8302bc75d477b8ef61f021b2c28506c90ac62d78db483df07bc15845df83f600e403b42598bbe0962365c6cb09bd30d6301860908211c5e188862b0d791546046871680af015c2a84c338ada159c2894c318c52192260ecc1d03bd2e366bf8d81069a30fa4dcc099137126ee6188b8d137515462a8833c986330d461883451865272e16b89ca8bdb140427c857a8bd317ac13241bd8a4e06f22f1c5ed0bd21af22f0c5e30bc21af275cc61308ba1862759c52f0c313ac632e82e49d4306747504eab81523ae20e7c5a9039e3b12312c6270c4a144a74fc3ed0b5e1b6c2e64e7b8d9639ea74cc36b078139f636886869cf7067c1f584e09ce3005c1ba4e6f87e239962d78e5f8da6172a699cd3303de07a46974e359c6a282272bc339198e39362a686bc9c8f1efc2ba4e43868e36ca67fc009002201d2565c19d182929660ce83128d8f1b1c565486390c628ec17a8a5890c70bc417c8a8e90c32184431801e98a7314c6d68ddf085a33fa71ec4291b5538ee03a8047009a0efa71bc3d7046938d650f8557143938ce5d381d783ae2ed2211cdad1baa108c67f4e318b160dba716c60b1c2312ec3474d9b8d561a7c2e345bb8b76366a706c56d0ace33826f5c76b0f7637663ba8732807f00fc56a4dc58ae636d636b85cc9aeb15142bc4ab98d96065c55c40d581ae03546f54d6d8a820cca375c6eb15ce131a6a3c14b029e33d269bcddb1b720d146d64c399b5e32d41c18dc48f9f038c3e74bad8b1230e238ec5a91d9118b6316871c8817197c2054b7d8cb62eb25b9c63516f910362a88b728227044c206457f860615fa699cd6d03c6))) (q (ReplayFast.packedGroup 6 0xc74039880f1056209c2cc8dba86b320a422d813100ba007428784fd0a16141402f880f103213cc41582f906aa209c1e785a30b320d0460a87b902da2f521aac05d10520c742b983f3069104c61aa835902620074413801d0a1e13f4285850517ae0d5400e831d07a628e445f882503423814178881487a7017440081a107b2381417887ee86ab02dc009800b00e60d5405b805d10520c741ea857315590d5605b813100ba0074414801300160c7423f845d104e01cc410881b0ae60ee41aa8e0b103104c6098840108fe20a422d80b7003a143c00984fd0a161414005845d00e6208427983d31035100605b85b707ab0c7c1ff837a87a710041ddc05d063a0c846288db7068e36aa098c05d06b204c41dd83e5100104c61ac801d0a1e13f4285850502622f5a1acc01d0fc211fc414845b00ba007418e831f00be11744108819103e382c40d41318262007441241318342381408fc2f1003a205202ec817003b047c1ac805f1052116c098805d0a1e007413487b50efa073415f82b71092226c449889710f602a41e988a31552376475543d390520c741f9857306a90d66287805d003a09a441487b51d92061c18e83210bb604c408f819b056e228444886cf08420c7418f835907860f4c2f9889686b338141768adf10610c5636b85730c9104c608f82b7055a0174009800b00ee0f5418a81ff02620d640cd88290026141418e832103be176c3158f051e9a108618e88931146228444d887b1472229444b435982620f5408f82b71782228a098c11f10520adc0cd805b0262116c02f845d0b6e224c44d88971ebe22641e7835910f50c560fa831482630f5408f8829056e066c156805d063a0c84449888d114222441dd85db0c563c1409888ac87ab002c0098077056e0ab402e81f906290eee18e831f07860f3c1f285f311a10c56414850f003a09a43be888c84a312f41bf42338c5635720cccc3108c104c61778e04825f078c614411f823e0afc15b8848824b1cac745411f80ba0c7419087b50bb6047c09788b30fee21fc461813103320284266810f0dce1c143798125046623246ea80c0846720a422e88c101ea224a097c11f0f6a004c0058073025e20a4322828900ba18dc287801d064209a46238c511892315c06cc27301b104ce29f80d7165504be009800b00e6048e18e8aac80871e5c021411f823e1fac031887e823f047c0318122824f0d4c6c24123856e1fba08fc127039a047c091831d06421ed42ed805d11661fdc46180a1099a04bc465813102e61ccc41482510b42374a098c1330252231441a886f1e761182097c0a10b4a0944399879502e639ec09981291192231479d8834824f20a43da805d0a1e0074134877c813f10840de405d855a01742494083824e138202ec09f056e066c190831f0cc60c742ed805d0fde227444d810f010608ac7ab888100be228c2d088a109161f3454188311e5a22b2041c897063a0c842ed889b033621ec04188a10d9e229444941278f1a1db44db4083912e0c7419085db0fde224c041831d0642176c44d8897065220a436c84d1063e198c44e850b0a0a197438b85b506c20f141f98e288107224c44d8321063e198c1948829113a0c7418f845d11320d841e288e308022364714405f863a0c7c255405d8776027c15b82bf063a0c842ed819b105221ec44d88490b52017436788a108ba224c44c83d10e0d0176414819b06420c7c331831d0bb6132c2d4889b021e049c44e862b0e1e04ac0978131106201743b587330e5a1e543ba874317da296445082e7034a08cc398405d816e0b14414801d0026002c19082070bb201743c98bed084a228202ec8ad0b521f7418a86f70ee61cc445088a717e20f54041874f0e4a017402f80008e6320a436c8eb90c9215cc4498aa911451c3e2d48321016e066c414801d0026002c373870f0f1a1d0c3988bed14b2093c45082e7040e3b0c212c45d1d72226408380731126018c2124127824e05fc3878ddf0e62073412843bb813e0adc15f884906420c7c331831d0bb6132c0cd887b1136225c08787fd024e060437383bb0de61f6a3fec82910fa061c6ef81cd0ff9220636786cd1d4622823fec31f016e004c00588810e661be43ed87fd114601cc44983e300c631c23edc3c30fb52206414801300160c7412885a5114615cc0398e8c90fb0c7418f8f350782228c2d086ab0d9a21f4399874b049e296410382e705c521f618f831d07760f0c37c87db8e9e018c44947b5855a124e15b888c813f0ab40cd82b706420c7c3318829063a22342ed862b0926027c43d87ef113a3d3c05488970be608ac79683c307de228c41888a11e0a122c55c4493814221ea04fc8ad092621ec04f8f351c1d124e3da87ef10520c8418f8663063a1f6c70788811112221c43e888b08ba21fc44183cf0652124c2008e2f09c638aa707c0a9112d1f6e18f831d0be60fbc45047b58fde228c0b78321063e198c7078887091a3ba43c687851e6e123477487930f6a0d841ef859711021f6c2d08f569c1f0c8418f86630b4a22742468a829bbf18ac14f4dd587ce3d6a46cc31f0642138c71c48418cba0c0476c448191b2128c240884099a30c846ef8dd5084236b2578caf119ba383c1c48cd09ebf228c2d188968903122424088e291b3129c25288d89c1313cc70488189e7f0f1c79f4e09863e) (q (ReplayFast.packedGroup 6 0x1634302440199ce34ea1f2c1b1036607cc0f08d3087a7030c19083051065027e01885d7013d042e085830a879f060c2c243c989fe141c2bd43bb8d8a19d21d5c5a50f850e2e1e1838a86f3196c5fc43558a5635b2124c51104910bb601a8f4483df14740f742c7834223d2148c1f50e7109d65678abe84bf162462e42498c5e097a0f3c34d0ec104be0978d2f03ce30ba11dcc0d1a8505ce70a80c2821b12740b840c3863a06d412482751d22030c124817307a6043473782ed047621b43f4819f07c23812086c1b1036a08f41e981730a1a005c1b98b7d0492219443583611b31030e1f2810d02e608ec4388249052221b4393874b0f2a06841e986cb0936122c433886b1e42030a148c10d02e60a4412483d3002e143427a83ef06e613c46d04291849206c40da8a4707a605cc25c848904760924438886d07be05c2061c17307a6144400d89fd096604ec765868f0872030a086c1b1036a08f412483cf07ca09d418e81b7036606d43f48871014216940ce86cd0e5235cc6b38ba50e860b1c16486e705221e7c08683ab10b909d60db81b507a63b9411d83e510bd0926124827485db0fb427a4275836e06d41e98ee50476217c178888e849306c40da82eb05d208f442c4247802206c40d980091be505ce0b981b7105e06d41e98ee5106609241238275063a082411d882c84eb06dc0d881b51afa09d469a424780360024081423781e21f7a0b9c23b02e606dc0da83d31dca08dc3f482ed06a908de12380170a1a10845c5886506e608dc1f9837a846f06dc0da83d31dca217c18e887104aa0f2443584970df505ce124823b06f208dc0b98249036e06cc42e809719760a2c64e41738492064c0db81b507a63b9418e81b3153a08ec1dd840102e613345cb88b7041221a2200c379046e21a4087880c846f064c18e80a1036206d404a8c19046d0de61e981b7036a3b941bc43bb87a606dc0da8ee502520de61aa885e82e70c7405081b703661b9c0b987430e66296434a86c9049e1df445d820910e5095636a8538849306dc0da83d31dca08ec1bc4247847610040db81b507a63b9418e81b30842217c416886d0252065c21283cf1ace0b24124824704aa0eec42e425584aa2162212c1b7036a0f4c7728378877713240db81b30d9e1c9c3a5874302e60eec3cf4421836e06d41e98ee506f20d52200c1b1036a08f4200427584ea33c2200c1b7036a0f4c77283791ae50f4e1e983e5836206d469243d587ca12841ea43e59072123441d43d58932237a14ac7430e5a1d2c050819d1d8a0a540b943d3847606dc0d9880d07a61df4156885c87a708ec42c8511036e06c427f8bea87a306dc0d9877c879f06dc6c443bb8c3a2ff21dcc0170a1a0dcc245849f093a238441e8b7d11d90a4e1d4884285230b2414882931aed0eb675883068757187415042ed8fe60bb43f143a5836e06d440e437986f220b4176885e86f30bac17b883282ab0b9c1d2830107560de404b847311aa055446643ab8ff2201c3fd87d10fc50e961d287f90ff61f8c3f98497032a25dc39443a586f2025c23988cd116a125c3668a4e86f320dc41c85a301460d840ce83ab0e510d660d881b519250d560d881b5148d0c860db81b506023b9218fc3df1e4d0c7640882b710f1017e0a2805e83db0ca43b6877f075a1a6c22541bd8012004403941318c7a190c35e41238c4e154a08fc00b0cc2199461940bb8a7e2caa04fc277037901d65e88d9c80bf06dc0da866705c901760cb849f07c2025c05d401d823218d44814019995e369c1cd8dc68027068c63a400b80be017400e88290026002c18e8075003215cc1a48aad078601cc1aa8a39104a20640d086cf1c0a32fc173878d10261cb429d876a8033017c00e80130032142c005811f00e6027c1e18f2b104a068470282e70482205417982f504362024796882a813f01d402f80130016017408f8073003a209c10e88290c6e0c7418f83210be60d2440c81fb0c8a0f3c1d28d431b9636a42ea8283006a027a08fc05d063a0d0c41481230c8a155400e88271eaa1b341e185c107761ee408f8795197e209208fc01d10521174271881b19a2106c20e8db280eb007440582b51029017e02e801d1052143c27e850b0a0a0c740988eeb00be01d4405882508b60ee427988190652047c0f68d40823f01742858505003a13f4287882900ea209422d84f300be0ee440c8329001604c4009807708ba206c18e832318b101d60988359023e01d21acc1a11e46017202fc13100be01d642282b510b5017e02f813106b201d41f281311dd601921acc853056a2282091c12300b9017e03a84fd0262141402e8579003a20a4287850b08b60de402f835908fe117427188211c12206a03ac4fd0262141402e85790026002c18e807515590de6009800b063a3d421acc05d003a20a4009800b08ba01dc40d848116ed04c600e813106b20f441ea837907a60be441283e580ba0c7418f81a11c0a0f0c2f988d287a7017447588ef03420f941e9437986f20f5600e880e86f30d64098805d06f223ac0d088d707a7381417888ac86f30d6417c837910021f9476b437982620d647a6805d1d421d2c3ca8ab106f10f46414857306b204c402e801d101e209446d882a86b304c402e801d06b20f4c1dc87e1101e20ac40c83d1014615a21e9c3590262017400e80130016) (ReplayFast.packedGroup 6 0x6f4116852d1726091e0fb8547046f072400181da845b1bc4142822d007e2ee2116c22d0d661a94324818b039a0a7c72c422d837a1bc4138827d0a5e073405186fd09a2134c21d822d046a2c4c5dd423581461bf421d852f0d66062c14f81b10d6e1ab40c285e71d66099c1328685000e0b8c73381c9041e002c1018afd024508b605186fd0c2a185c2f38bba8403028c10086fc841310f43e441bd81461bf426884d3037a08b411a41bd837a028c37e803f040310ec09741bd840206f405186fd046a3abc32284370502082211ac23516f20a1459d423585020a0c5aa42018d66062c0e6829f01461bf426884d3040208b621e8209050609ec5b18bc484132d94586839b16e9080605186fd0ebe11041378b5f04da2d820e7c52d03ee356a014c1cf006600a456e41cf968a009457641bd837a0a0413d8b42837b2cec13e8b6082cb134426b83fd02c9067e15a82b7125d065601b810283270ddc5e4417397922bcc5cd412982522e8a0b2c915176105460188c0e825f1914768412992262eca08ec1a1182902fe2ea85d7179e2b8c5de40a381462f641ce8b1e81470e5c1cc8b32812b1ac46e94061951a12342e5405f8caa0f1c3c2878d09b1006e1168078802f0a140908164801331ec004835910b100260048cff002e06c40da8c9318f6018400d4011873a36c2004c0110012047200dc1b70362025200bc01700be02fc2d781290146006c0a883ed0ffe31ec097415180be1892097c31d0142030c17383ed11ce21b436483a882530ad400b80bf00be1f9c09488570d8a0c7406182e7014231ec14941298b5e030c17386810b8e39ac1f68851079205c4305884e817f06c40da80bf025231ec7854129817e13fc283857907c904760398bee817f028c27f85070aea091a051c011036206cc00486451be5017e1e180170a2200440d884ff0366141c004805f014602fc30b8457067e15d40398aad03e6080442640bf802206c40d9850708b619140de833f03e61eac1a4884c814716bc36d801b0c8a173202fc3c3002e017c05185af1b8a006a051c0a310060f8447240a387c60f7c3ff405f836e06cc02f80a307ca3b7c31d829b054a22c43f883eb115d028e42a87e707d6214202fc3c3002e06c40d980090b5e38ec02f812f0fce0f9c426405f856a214200dc51109fe397c3094017802e017c00d4095985e2434623405f87960f7445e401b8ff2005c1e287f4802f030c1738e1318f6005c30e835910ca0e1c43b4017863a187405180170b4a030c17381b1036a006c41b8305159630b4432401b863a187405080a30b4a030c17386cd159608d452c874b0eea0e2478a40178146017c00b87f90fe604a418e80c305ce06543f686cd062608dc0a8874a802f028c02f8c7b002e006c432886d012e064c18e80a10b4a144427f850d0a0e02fc37986f90eda1ee455486c710d2116c43a401b83260c7405085a5012a121408e88b9116a1bcc37c876d0f722aa436388b708b622ea00bc01b0022005c004835910c105566828cf304ee33a202fc31d0146017c0aa80a101860b9c04b823482ab030c173831d036206d440383010fd230b4561405f8146017c18e815507d21b0406182e7063a1fec3f4864d0932166475287c682ab028c02f814702aa030a051c3bb02e6073c16280a3033e22e419088e9113e0a8c14a419f833e3ca4061419f81860b9c41983d300be20fc1ea817081470c7416280a1039e05cc1dd80c305ce028c0cf882d0d9e0ea20cfc19f01860b9c18e8209059a025408e86f70e921c9a051c0c305ce233c43688b900be028c46f42cd90be017c43542c5839e05cc1dd87e30ffe1fcc02f87fb0413123c3a380c2839f31ec0b980c3058a0c1a0b9c3b90776030c17381731c261ffa0b9c0c3063a05cc31288e9119e0c0c18288b910da08246f5876b06be1cbc5be873f059a237a0b9c1cf02e60a5606182e7063a06dc0d988cf115e1b1454e8a5911ba1d2c3ba871d0652231a0e7c0c305ce0c7431288cf0d8a133c2d48ab714b21d2c3a187450df21dd439687ad0e9e1eec3b581cf00b6214431088b905fe0e9402f886d0c96237c114879f12d211b414a4621836206cc739862111ce15cc100462581860b9c709461d8fda0a8c3f883d1057220121dcc3bb11ca030c17383b902e10eee286801706e63b021c3c31d01860b9c3628ab714b21d2c3a287750f5a1f4c3dd886b07120e1c02f83bb10bd01660c5818f00b10156295861880a3015402844938926058a30dc4fd02c50676046858f042d028e051819d01320ea41b080bf0d2a1d043794605839a323c2a3803e849b02cc00f419785ee05c2095c12b032e09321ebc3d716f5101e06b84068be7196c34445c18b0a171a2dacb8300ae2dca2c2c6b10d461922158c573056115a624e8a828a930c140b4453f8a923932005c00b121114ee0058afe8a73002c776451d80161812289c00b1afd143e005865e8a17002c6ac413f801604fa282c00b1b0513f600588a889eb002c70644f380161892278c00b1ec513860058c34899b002c619432b80160caa159c00b056504d600581348823002c20844cb80161d4a255c00b1569124e005869c891b002c770448180163a6a23fc00b1d2505ae005816a88e7002c670444b8016398208bc00b022d10e6005861a803f002c00f44258016144a210c00b1cda))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc2ca456183fe39e42b045cf95ea316a2e6c1f50b920fcc2ccc4670b2b2dcc53d458b8a3a11822a7c54f0c9218ac0ef42d78b1a0b5a2c1c59108f904f609e802f01c60b9216fc48d0b561aac0e28e670406000c0028c07042e0b7a08dc00d02350b5e16b82148b031b5c2e0453f82f6063406445218b8e1b4c18642138426085400284f91ccd03de4ec80f713191446000833e8a1b398c18644ab8cfa12aa169c6a905a60a7216fc30904ba0b7a26bc4d715a20d4c66944ff80061212276c4c7098610c433144d989b2016226fc6d103150fa60e181c500060fa226cc63508cd135e6628ccd069a304a214c42905891356162842d1c81134e330842482df137c318842480bb05bc02e4199833211a202fc49d00bd13460058584835706ac267c0e51d9512ae34180588933346c6914493990a322c1c08c88890b09dc19e44818902346461283471a3d12062408353068a3082240cc1f069a343a23ec6330c5e1092236c58b00b1046e00a811a88832a5c10b443795160adc4c0442196e6119a105c17f0566082a20ec4390956023a20bc6a70d72171a209ca79166a31941a28c6c824f2e3420981271881104e1a283471885026e04d809911f510162a98472880303741bd43eb8b0a374a1f4c4f703b906460e68027005e112c0c843e58da21a221f1c6a90d3e19221eac11b005d086654b821887a713cc06d43cf850a35421e5c22d0b8d0f261f9846681bf037c00f436386c610021e3c1a30272058a1ddc281050a352a154c2a915a50ee66a58e551bc90ea6045802e874b05ec0c680cc870f1a8435885ca86ef038c08d4367855a2aea1b2c5d31e490d8e1438d9486b3149c018890e865f33ec3c1431d842e17b410b8c5b0a02351c2bc422382fa099a110c31d044633541108d868447088c1178ca4865b11f41e743219a06027c6c9411f861e047c02c431d992a357c1148d388283050409e801e86370fc473540ed822203b20a1c015028639dc24342df930a0b7a18bc2cf0fa9014e029804f005d0b8e28c842d16a5071e01c81c6859b00dc04042c5858a0b3469384271a290b3620d841d1a390b1668b8d2a854b02240174295852a2da452a42958b362b32149c02f09fa0202028ce5b13de0abc04940018002014213bc0010a7d09be000849284db00042104131800204c2123c0010bd108de0008f12846b000439a422d8002394a105c001188908060008c0083df00045c441e9800216520dec0011c8d06ae00085e2835300042f041938002395a0c8c0011839062e0008716815b0004056418580021efa0bec0010bd505ce0008a8081cb0004072416580023972099c001082504be0008c8e81b7000424040d3800239b205fc0011d11028e0008e68810300042e7407f8002036a02cc0010d7900be0008190805317f43004017940e27b45068a051e7e282a000c017000200a456a8b0f15ed005e00b84d700020c5c269818b0402020402c80a317ea2ccc5a88c0915e600bc2928b9f082e0dbc03f807117f616045c885d50265028e000818b0402020402c839b0002148418b801709a6135c59b8b0901a62c940198af3162a105c1b8858300e22c9c03e8b110baa02ea02cc001070200041c18b3280532b6c0b286370002016405186fd09a213542308419087a10c40148b4d16aa1754584802f187900a600080330051020600084d7002e2c8c2768b2080e3012c0fc8f48807f0fac5094001802e00fc2e9800100b201c45e48af3192208fc51d40718002016426b8a8509a60d84543403f807e2c3c5e6403f97b20e5458f4001802e2bf45e3817d00022f7405f805901461bf426884d509ae119c2308637083210f42188b45179e035c0388ad50a3217fc3de8779163e101401f802b06520cbc44a86de80e3028c37e84d109aa118421e8b4508622f3c06b841908ce18dc00b8afd178e05f40008bdd017e016426984d70ba601c45b2832d06520cbc0d4852700622a4c2ff87bd0f361b7c2c0807d06ce064a038c00117ba020400b8afd178e01c40c2408180b21a94359836315a901c626b84d500b22a441e6801700b615541ae87670f26100a022c50309f615e2000cb1f01461bf421d803f025e01c40158000807f020403f81728003028c37e820b179e035c00b8afd178e04bc01f804515aa07a40d581cd06361b7c00087150e4207bc0e88b65051614bc5de85e7046a185a0c5c0a316ce1bf2094c4fb0aed00a626a84d31772062c2eb85d50251005e582841902ca028c37e86a50d6606f4218843d00522b6c3248a89177218dc02c8017168a2d345a485d5068e30f200bc6371752149400b8bb2839f149450141bd95da2c0c1cd8ad881f3175c14580f90d220d920b2c4d109aa0594230418b80b22ea461e8bb8830b016426884d509ae2a541948aa282fb0c5c18c8bc682cb028c21d86fc8213000c3b7405980b206f4116852d0d761ab435281090c0a07dc11b410980b208b40c586b3053e191472c4059837a08b40e781cd02ca05f45dc827304fe01645d180a302121bf202cc03b0d66062c14f85d303621ab40c28bbb01be1ddc171820d003e2a2402c418f854624b20becb41050a2ee20b2c6b30316073c0e6829f037a08b42e9818f02fa04140648e59062a05920e7c1bd045a028c37e826d050a09cc13f8247039e2dfc0848b80848f14b41238b3c84db) (ReplayFast.packedGroup 6 0x12a41b8836103360b0c51a8a5b14be26f43868a6086c3125c4a6894f127225044a2891b128e264c2d4861f0c9a0d843c38f3886e30dc41618bbe81d70c4436d81a707e62dcc31a8e7908ae176c0d98547175e03ac2f8856f0a1e123402c43c59b922c8c7b0437194ae0f1452d40838042017c5ed846f028a111c5a78939098a2504041849703420dc2237c145079a28e41f880cb081301c45b98962879b017c01083cd0b920f0c1f883f300ae05145a78083810610242374447888e0b0c52b83d914c9111e49f83d912910f3602f85c907e610840a2c05f0042273a02fc3d500421b5c29981b3028a15cc2a38ec70ada27a4206862b17d228e44f183cd07e6170c4f3818b0bd2143c4ef805f13c90f361ea8021081a28e44f189e10366172c5d78447091a068c4f3825d079a167470941458a66073401381b30dae14542e483f107e6015c6a78dd30a760fac2d5851d08c2157c73c81190bb616d42f380eb028a3acc10285c1818e0314017455f9a9a301c22a804b0bca3acc102453387aa008429985730a1914ce28a81ff0a66080a28ac3d5004214365e1892882df05bc02c44ff8dae14ea223c1a7175e151c2e443638a2a2922077c0ef06c50dc619386768117022c1b8405380a6076a1eac02107aa157c22384ff0b86143436b81e10ace18ac2b681b30bd20c447a4800f0b81143627f86d70abe0c6c1f9802116e614322e0c1e917d113fe06581e10abe1b5c2e5862b18ce336a223c55f0dae0c4401085c907e217046cd84ff03e6015c22344ff83c2070c27f8447955a111a2e0c6d703c2170463385c68b8307844bc8d328abf008429ac2bf055624f2290c1a91e11145617d89b4810724e44a48941128e1b3c0d080828a1b0afc237c46f1291131624e894e892f1b243628a6688df06843678945127224fc452894088bf0bd417989be888f0afc49f43ad875a0c32220c63508bd0f5616082bf12990f2e2238928825f009c09743c7878e0c221e4ce951e390d9e0bf808f08950cf617882f913990c7600a808b02c90bae245849f135d0b8e49582d78586024a0f5c49d03d50b5617582f713810b4e188844b003e00bc07382a08553130c22e84c484bf04fc61f422b855a28020b2c16507a908a624f849b1355082e5128497136107ae25389b083bb27c44fa89fb13d63cfc4fc41c7856a0b040494041861e00ba010c02100821722034c0c300161a2200ec01d08cd0146188842508fa05f45f440418042082c10e80cb0eb2324c020856d152e0c72020c21d0042032c3ac8c930416032c2f684408043010412f805100420a2436b863707e2082c10e85b70b8e1f5c64981c705aa0f243ec81c30006001461182a918de157c3d280190e3e0b4c1b385f719350106114820b043a188a010c0510c6e0fc4105821d0b6e02dc115825f038e0b5c0e281c309ee14542978003004200ec0ee833d0c4635ec3ec87d700820aa42af87a90dda1d5c03481eb1ad235ac1718cee8433086458042d78456097c16ac1c70416087402886d70b8e2ab437780030385071e02886d7041608740e385c084bf082c10e81050457324c114c22b045206d402886d7043a0b7c59c85c70b56097c0d184d9061908a6028821d05be0b5c11485c3045908c67098a2c845708a416f80510dae082c10e82d7152e316c1e54229962e2edc1178b5a84330e24727412789ae049c1148412842b07140e184f9000a0dca056c92b057224d2028c0ad1a9e082c0288219043a2ce453d81c5038613dc00182ca815b014410585fe80cf019c5ac8cd880a30864105821d0a7e05d459c82df192606d410a850109f214242c485ed0a1614846a786d3015a0c240ed82cf054207cc028421587e6119c10e8c9305be08541678e7914f50866105821d12f2031c06283f304160b7c6498219061e0b54118802e8433324c16f820b043a08646a78417045508c66aa87a6843317b410c420b8a1a082c23780ca84170fc4105853500ce03741188cb7070232ba118c2310706371a2c5ccb5195615861a28cac8a6b32ac1188db08417082c6d08d97073632a21fccc2f1a820d1c69f42af87f2260c157896e8a1b082c16fc0651a7a32a41178da08417143410e820b0a6a06c436b85731ba614ec1f585ab0a5e002c16f45358a1a082c2b9821d0a672c741f5451b9a023d4c67c450d841615cc102820b0ae6374c64981b50b920fcc2c4821d1756374c2d6857307d615842c544d98b5a13421e4c51b0a2e36c21b3c2291d1d0b4e6bc8389193d082e1058d4f06ce032c1f983f102ea2ce410e820300ae29ec233846912062e0c22a80e905a610d473f850c84170d9c06583f30416178464943678416324c10e87590b990aa629985370a6a0cf46b5422b842a04cc184420b8792353c2e483f3082e08740ce822b09b2082c59c820300ae240c1bf420b878608740ce82d7036a0b9c0fa8b1d018a031c105802f08ce2dcc22884871872006457886390c020d9c1b08e1305511806709899a89b30f242e483f3082e08740da8205018a031c105802f08ce046453d43c9843a067416b8a7b09b207e45b983c906f5136618880cb189e0fcc2e284d88bff087408245fd91f2018c4d34591800e07a2294c5910849149629285291b9e358a2f5cd21068e309a2f4c30f00b2134e05f84d28b071aa42c145e388ce18d453d45e188ce)) (q (ReplayFast.packedGroup 6 0x9c5da8ba703ae00b45ad43198aa225cc3c143179b4633d42168d968457138c00e41e5833a324a094c503025105ee24b822a828705ec0b0402d8a6e07940a185a7005a320201fc8ff142a23fc1eb803e85ab11f407442cb802e01e2164c17702c1047e36b811e81f30a1407c412b891e04aa117c0c30a0907ce2cd8b4a83cf05442ce41ad85e2117a0a8c2f105a904be0e6812e828b127c6e141438a6e0542089cd3f1b6208bc65540cf99d2340c1178c8081771bd4489409f802e00241ea407d9b66362c69f809f19ed00861808244802f005c1f985c9002e2214627801707e600842b981a71e0e22142d585288043005c0d383f30042033c44285ab00e30d6c1bd4021802e0fcc0d386db06360f14038807d004101865b582d28043005c1f98387110a373436d8021035a31ec5f380ab05421e9c54680610872132c089846480fb174c00b88850b5600840d680ab06a1005e0a1807d0592005c36b80bb0b8e16b43158be8828701f40a2811502860f0c05d80211672177c12282e71c2607760ee82b7056a24ca0eec965057e27ea0cfc1e7033e0afc4af4145859201f400b8ec882872f9c164807d0c56005c15080710195040e14e8be50895005e03e82c9063202ec00b86d70b8e0cac59c81b70a76040c12e850b0a5e1612081c62b0206003c165410395d2161200bc2c90dae0c642e385ab004201f46cd832b063606dc29d80bb062208fc12282b1028a0d443c183170346001400680150286040c24281db15d207cc0ee8017137612041438af086330c6403e82c90c561b5c0db80bb062200842e1805902fa047c266858d047e1644740432b86320b2436b807d0c5602ec18880210656171c2d58a9709da0d4611f82b104350cae36b81b70a7600842e1856d00b205f4212858d19c50c662e483190ba6032a18cc021036e01f416486d70b9617242b6848d04ba16ac05d80cb06e608fa18ac41f0852386a171c2e3196e3c4465842e385c636a41cd8dd085c70e541c78db0859302ec056c1c705c60adc05642b1847e0b3c122428f943e0b0c498428d94560b0c49941e7833e27ca0f1c39b1a3903a65f284f0817701f40108c7b017601b403781e30ae61b5c6e9853b07d616ac28e80e908c1078e05d806f00da01f423380e9804231ec73c8b73052201c411f8f0f065616d205dc02118f601f459c80bb0ae63b240418dd3040a16ac26a40bf85720adc4c740bb80fa032c1f8846708d22dcc02b80e9167218d448185db086a0754222802118f6078405b85b5017602fc0498c970826120426b802b07360e746308e1d03ce380205fc0bf0572041e15b8982817f104c24084d7050a0e7463540bb8196313c2b785c50bd101f603e8a7a812b08e457c407d817e020c05f85730f56025418a82b10dae374c29d85ab0a3a01f410180570abe118203ec0bf004215cc3d58095062a374c2d586d70a7614747788d9b082e17d40368925018e03140ef846103fe0e0c26a8eb300fa00542e885e50176035606a8965054625d206ac2ad056e29da05dc06f020e016c1e185a101760d446ff837e8177122426384bd0dd60bfc37082e704720d7c286853f0176035432781e3064635c41648d6481ab100c3c686cf03421324339879f03c60c8c6b8842f04e20a3453e40bb88061e3c3b487910eca1b3c0d0828f0c9e194c0f18323073e2d7421780d506ba0e8418c802b0a2e02ea29fc53f055a0adc538453f92ba0a8c4b6428f88061e3436781a1099219cc3cf81e3051e0c8c4bd8a7d01ea10ba286ca7305460adc4b7439f86460e7a0f1c991055a2af205fc7a7017e143431f856d0ace008463d81e3189e14fc06d41e3817e1434322802118f6210431f856d0ace174c11f878306f6274457885c30506036c0f184488a1b1b4c2e385ab0b5a312c26881b11a661432299c30104350dc6073802e817f1e9c05f8371189e14fc065856d07e2159c116878900310dc605f802106e2174c122422b845624c21b8c3710f4d14a6514837a83c7009c0f18b5a86e30dc42e980be8a2b2e9c28a839707322cc228acbff07362ca2238c471176d125e15f82ab12e10dc636b831b017e008411f80dd06f6170c31f8bf300b22a5c63c40bf80420dc424b81751b3631ec05f824504820b8410787a709ab353c36b853b0c921474223c5e71d6502fe24b817500420dc426a82390f4e31ec6a786d70a76192405f851d088d13561b8802105fe125c06583f109a9125e01083711e1e125c27687a68a1b211c151884a89db353c75486d70c91125e122823f01ba0bfc24b437186e21e9a1b9ca9704350dc636b85c70b5a16ac6a786491b360c6c0108c7b0a3a13b429781c91dfa3acc78d80050bca05d41b883730dc212f473144ed8042091411f830b19be068c54b814489ab08fc06e849789da0dfa237c2630c5a0992158c3f10561115e1598088888f08fc75a8eb287ab1234294438380de10e408b80e508a9017e02f8c170702306a02fc39b070631ca00cc01900bd0226044821a879b390426a8e1905890dc61858cdf04810bee4e182fb151d0d8651f84c2828b008459c8d57047d03ae0728236803300641c083891955017e00c8e8f196d0086010815300be0f54010850d010715cc3d586d3082e353c29d83eb0266002a02fc3cd00be008404183f31b9a069c36d8e6b028a0f140758c0308ca) (q (ReplayFast.packedGroup 6 0x4762d2811c833706840cd89648a2f1c8c0084511896a1a3a285ccb9073636ca1edc50b0a210c861ed83208a2329541ef8a528a170f641ed8a628a13005c54f45058f060062267c451099d0b6e0be82db00b1025604a830c89ff0fac1ad433f82523c2214ac2951b4109de13b833e851738fc784405f80be2e1206cc28b01b1080671a855b04010e461c88e788943149429144059dae27ea1c9c687080a1a3a1b1c1ad1486128476b416f82de1152110c0e304410cf6722833d1c4a147c711433d8a2e146471341ad835a0cf41b14221872629041114043808632441a3822088eb11d410c44fd94860bdc4e3421984322baa065c01709fa032a085ccfb021513f663480c887e70fcc649433d85ee0cf2262cc81197209e465344b7898a2522111c4b7044502e662480b91955017602e870a83bf04bc0ef41eb83d626cc24f8a2c89b3136404944cb84b6132a13acacf04e911f6322847c89db141c27f40df836e037a20ec06f083906460d9819080d31b44034416789fa059a250ca49136a128452140ff820203fc00f43cf8a0618bc5f4428389da024a140c48b132d09ee13d8281079e33aa140c27f04fa33b20b7c6a102dd09ee140827b05063432278c4f11a0a09f46d144f184fe0a1467a44ed8586254226cc2c31239098e071826289ab04dc04744cd94da2d5a168c73b0615058e16881628997367c00f44c99bea37ec1a28df0889f001c560407788a2113c03b44b7861e098a100cac70ab22b220b0c20102c112be6df8e4318ad0bee17d8caa8933000c74044978b4a29aa20fc423083e38f213ac27507be27721d9c4bb0a9105e60c0817902c10ba617482f512f90936058824c84170bac10542bb85760eca249c0051e2d0b7601782dd06a1123e5188a2e890f129425189b284cf2574177896a83a31d6c0e8416f8d521ac435a816e80830104133434d96e21574703834d1c49120e1428af084e7120c14282731a0d120e68682711bd111f621f8f08862b0c54615446d868e321a152c4730d11021604282a488cb263c15c8960873b104c26b839d07362cb219cc339067614042dc409b813626e222fc4b700210f56171842907aa1664224c6d7002e11165d085c6886b11842428454885f384c06a43b3876600ba216c67b02610e5600b80090b56136216dc2db0729106e525893e87ab16641ea83110efa18ac6ef811103d2170c2b3817702fe2dcc28885730686067a0f4c6d7002e002408f81e887ab16642b9818e86a711346634107992e041c04942fb996a0d4c60842c985920bea1b3c18706cd0f361ea82b70799101632e830687af05a456b868e87ab024c1618964879b0ae44cd43c59c26279a1d0c337003d0aae303860f08490a3e664828e831f0aac0c78448872b1634334437380ae0dca1c9c0e304cd09b60da826c8717005c1fb426d84da015203bc077005d02ce1df80b31e910e260c2842486e72dcc19c87510a9a0a7a1b8c47d05350afe5f48ec6831f0adc0c742ab856a0afc155895a86d33d24007839280ab190431d80db035201521b2c5a51c410d46071826880c3018415a83d6865b10ec263432b887a328a164c2f505e6275212cc7c50716096470f8395199506ee73e81bb0809022e09f808a82bb05fc164415982ba0564017432187b22aaa18dc13f090d0c5633d818485a718ac16942d98a1e120a165c6b10b050b1627b8ef88563007c071c0e306e1082622e80ac83af0f34162842b062905ee249849907120e6c688402d952e00b2075c3eb06dd00b60168ca104120042016c02d015a0b8c16586450c8618f400c801107421c4477b819f076238cc02c409199ee106c67e402d994200b4048817b069e314c00c87cb0a1237ba048c02d05c6006400883a106563c6203bc32d01d500b613280ad08ba00b4323863f00ee0b2c19085d305c60fd400c801103ca0ec41ba84af09620dcc742836480ef00b4056845912c6191c22e82e300f2031416583c507e9018649d82bf13b500b61718ca11a6202b422e8079018e031416583f5005a00e44bc8f1b00ee2cfc27c84fb009a0124030826707c616141e083750122004415d84af0962025203ecd011bc609e46c84061862218ac030856505a209a416c8240805b0b8c056845d05960fd465084590c6e01e406380c500fa10b42c283bb078200b40b280110576112428083d480fb0b8c056845d05960fd4650841900f2031c062862b085e16141dd831b0782000c008819f00fa075c284858f06d20ac4649875d1a66276a0ebc311057600bc14b8d3303ca0d444ed407d8c6e07940eb807d0736158465a43c5803200441d883c4885f0b8c216c3a100310f161e28ef7031510a6271801084cb10ec00840e79aa6179c020c0e701c60104132441787d60dd21ccccf719020e6c6814011873232ac0088dac8733105c1cb8399196d105e6ee839b19650fce06e8018859f324c16782de87e31b4432443eb8b0e11b20f2c21d03c90e1e637838687770eec67482831a090f5e15b892887ab3b3c69943cb8c12036a158c2b104d105561588ae881df03bc0aa409184821e8418c80910b810f161bf83c10e210e861d7891715c90e7e368868a870f1e2402c426b896605a2048c2d9012209aa1b9c53507950cae73c8f010bb50c8628084f90af10c6e54b8b3f01d1022609c808883af35241908de4805b) (ReplayFast.packedGroup 6 0x12121e9c3bf07a50a4e1df8292859b0efc1664001877e0002137c3bf04dd04c61df8130848f0efc1234235877e08d20dec3bf037906a61df81a883270efc0c9417d877e05f2072c3bf01c9103e1df8eb681b70efc06d421b877e11fa040c3bf010101fe1df807e80b30efc02c402f877e00ba0d5c3bf035504ce1df8017001239fc09982aa810b0efc042821a83db168c55481ed0ee21ebc3c086930b7d01d603a8067035d07de0fb8104881331540908d02845b0efc11643898d52134a13ac38904e9100627184c8872311641c84185877e0614097820286730ebc19c43f78a0a09021fac1b5003e083473343cf8bce184c2468dd2816716bc05943cb9a16320c1cd8d0885ab083c10682d4877f11c45d342bf8a8e0afa1c6c1b3091a0f3c62541cf803a02ac01687ab0871053e09081ce829305246858c8b029e34a20a6c38d1e3e2bc20a4c3bf029a052467243bf9986052c6fe4033891e283a015c5d71d39009601580250066304a1d9c05f024205ea1d6c43308d10cb619684c7097e11a42fc86d1095617ca196c43b065a19fc33c85f900b10c3e284801715490b5e06182d6827b0c3c09e418d831a13fa16ec6af05b90e9636a83a4816302c474c43ab8bf210d202ac52b00a90da61b48ec6862b1a0418a41678186059a198c1b508ad0b762f782dc839f0a140e741d183a20cc21d4c60b1cf90e9632d88f6871704d40ba4389802e24421becebb01bd0d761228533047d006e00d820285d30ebc28c41e39a5a078c646426785d2099a1adc57308d105be2f284ce822f045c0b742998d561d543814115822a0a62140c49d0501095e35086a90d6204da091c123084904b6328825702590d4e555801712150cfe6b78c9b073635a213ccd8b19ee09e46d94333891612545164311827e1052158c1b70f42023415843058366038c14b83a9003d0b5e0a08ec285970b2c3c589a4859703c456240a58baa029214fc36705960a7a152c52b066503ee06b86ff024203ea145c57d1dc60f52141c62b07e109b60fb824389323d2211bc01d00f105e66f68e37197905ae3ea85db08dd050e2958645087605e43084139882e005411b413780b204c434c816a8017002c182814314f61b447a18305028629ec09b86590da21a341208479003104de0a18a7b060a38b409b865d0cf205a41ad8240826f050c53d86d1060a030c3048603084a04bc005818f040638b409c813709262b9c57a4139828629ec36883050482030c3048603084a04bc005818f0406086c2bf81390ebe354c573844e8287090c0a1426b85060ae415b895684870c14708843f0765050e15d846900160c1406186d10c56192430481430cba196433c847304d607542a48efd048509ae7288dde8287002c368862b0c92180c3048e0306220c1406182bb00b21044782839106a609b205fc1f5048900f623280bf05ad002e182800b007a050c0c1c0c30da215ac2b882a482870c1401e8e1102530aec234403d8c8a00f471f812908fa1522094c4bb051501163508f4080170c14005852d0489002e00583051c5a00f42be400b8e263a1c01e8e81000e002c6ba804480170c1400581830285002e01e833f0c760c140b486790cfe030c02c81851876002a022c30502521b447a0830502ba09ac01e82bb008a2db2094c30502ba09ac01e82bb0aee04a42a1841508c505e633f867903520e2201ec6d31c06005c15d803d07ee397c1be837a807b0d7418287130a3e05e4182835d0b5e152425d87131cca00f4296857b0a8a0f0423c8240807b14b436980c31ba613d41f280d31e3600f41ea435d8e26147c743424382d2090c1adc4930435058e0b18168864f2ab408342d38d0e0a9c32c86570a710aee25c8010855f07fc01642a787c61a1a136c3730bb509860f0802d0051089609a802c804f073401381b30795085e1c583f4835f246c15b89b4828b085c1d640fd97161eda051c3ab1e1a1c9a038caab056e266200ec01700e20b8c1fa8019076200b403680fd03f2031c062801d03f601bc11f81e5028a068405141459292051452640a3805a07e400b807105c60fd400c81fb03ca03f411f83b100da031c062801d0ae215ac037805b028a106c008848907620f0c2aa801709b618fc32387910eca0d7423880a307d63bdc23b85130576046c32b84590979051618883d10efa0b4c1b685390c8e05f207ec0fd0bba2e9a07ec02d002e01c417183f5003a15c42b5806d00de00642918b2f036a3d1c136808d0b1e3b543c18551003e13cc3308261081d0076016801701fa031c062801d1dce01b40fd806f047e006404685510f42007c53d844b035d03f6038802d03f215541ad80af0f8208941df86b10b42336c00b80fd054e051448f422586b61f04038855500b60c9c204801712460abc07e8225054d0d6e00e802d03f6100411f419d81d229ea00ec01d005a07ec1ad8c93033a0dea1adc35b139d0076038802d00da07ec00c801103ca148c00e89ce86b700b403881f9084101c6038835a870f0fbc26e4071805a15c42b5807107de005c388837f002e1c443c48cd70a2a028a038c02d171623c405580710ad615c436c863f074a0e1c1bd407191e2005c76d807086b7006400b8edb06b60fbc388801086b70d6c47840d38b86034c29045238a8a385a28fc1f703f60f5228cc4e307161c4205ac0470169)))) (q (q (ReplayFast.packedGroup 6 0xc40c74167806200b41ea854703b205dc7648043806200b41ea81670f3a18fc36b819f03ee01841a185c303d2062c02182df002a272a0b3c6d70062059c0be825d0b5e152c0b541678ada1b5c2a38031002e0024246818b0a1e10341c8415f9bbe063a080c1a302d204040b341478062172209cc47b027104ce1f1818a8147051c10b801d167205d421a83b10266051c1e186ab0d4600742aa801706fe0d847778af1076605ec344828505ce25444b280a312cd00de03d81a3006d053e0018c06828f069c35186b1003a03240c68ec08267005c1aa404380c2010c0cf412d8762085a094c3eb06da1b6410b4113893a2892028c36900a1040e354862904ed03ee12683c109aa0e82035c031002e01ac00d40cf8f060dfa053c0590a1e105a01ac03f013900c60088129087a00d467b851f006a044c0f08129083210c421d82e309c604b401a851f00621284725871b0e021c543bc80311b66029c6d54035825a078428f8129087a0b8c01a80cf08321a5c08180fb05d217ac1cd846d181503ee094843d02f600d609681e10206147c0948419086210ec17184e3006a128409987150e361c643bc87010eae0c9410b80fb075e12bc0538db7068e3142053c2870baa101c1a58e7508d6029a07dc035028e0a1c0a7838118aa03ec6eb414f989a03ec6e0414799ba3792099c2ed06b20ee2096c2e30a3e04a421d8431087a10640818d3f1a9233a46a58d4501ae2bec6178d3f05d20fe40a7412986b6138c1714105802e002418483891311040e1718573020610a4233410383f215cc2ca40d3887a0042057c1b70842031406382b306a100fe34280108053249c15c891c804704bc0ed400781a6001c0058023015e002415d810306060414094802907fa02b4270842c805304a40168029015a0b9c004842d09c200fc5fb823b078904a67ae8395015904160118007062a040e003841a81a7001c005866f0045020e0ff82050096077a003c10301a6001c04180230c16002c05788f3020e0f9c70982e707ae0192081c023000e182c15d83cc81d71a0433d805881a7008c003860b0016054a003c0070046034c3698dd3084a3d72069c12901a6020c01180eb0cf605a2075c023000e04c2069c00b00462b5c00380af03720024455820503fa151c02a89d28107001c011867f0cf212ec0578009010614bc09b4083800e008c33c81310016008c34282df02a5001e04180070a82008c29586ab0d461ac4069860b026606f2069c023010603ac00386ab0d4602bc15d825901a60fea041c08301d7008c0578009000e14ac27085af17c5001e01180af001203ac2d985b10556001c00884930d461ac425984170031001e0578009004603ac00580070bce104429782050b9e008c2f380af0bb2113c1344007804602bc00480eb09c2002c2bf8bf7020a040c58d8e67000603ac2d986b10046001c101868502ba103a082c52f0207324c0a940eb81060042003c02300162b5c35586a30d62267c39b8b1d039606141018003000e2ba4207408389661ac435180eb0031008e0088023015e3af417140238046020c00884bb025102e606f810280d70134101402b8da20b4a011c02300162b84117802b00160182015c02302be0c0c0058ae119263afc1bf40238016008c08280b908360c0c6498ebf0031008e00580230386071400284f9005612cc15a402b8016008c0e1800708360c0c0e284fb04d213dc001818f0e6e3b7420782a0804701ac016802304c2063c14480b90772033c1dd802a80d701ac0c7841b0606002c33e8bf709be02b2035cc93017100ae20d830305ce0aec335814713f627c439387430e7a0d3c035802b08561012035c17919e634ec6c7852708560d640358719025a1b921a7c30313e20b9c12987d51d1627f44fc42b586ea006205cc41b05ce002c05782bb07c20d3c07784c512f20ad447e83c5071e02e21a7c41b06061f541a782bb0016106c17383030faa0f8421187430e7a3d6420f44238e4e0ad44f3441f8606294417382530faa3a2c4fe8a5c87c3106c173800b015e0aec4838a430e4e1d2c3ca82bb14860f84201441b8016106c03380608837188c117c2df00c108963ea834e8123107c0488422815f068c15d80cb044a00440af80c3097602bc01680c502c108961178e6302ea007401687ab044908be25d81a30576032c00e802d00de01b411786850d060662066c5f9083502be0d180cd015602bc12c84b317310626219818888cb14b41454415875e013410b8e3109ca105216ec6a905ba0a7219dc15d1d9107ce0f98b0b148908de11b828a83db1b6c2e3400180020cea087c10f03d9118e4c58db513ad115e49882b713ed0f4e22b8971054625820b0c1a302c10e2e26883d282c30e2c0b04457856e10fe1568a74877f254c15b8a68806f08d401b80c8865b0efc196416f877e05ba12bc3bf04ad10d61df8b9c860b0efc182431d877e0c7209bc3bf026d050e1df814282730efc09c4277877e09da069c3bf01a508861df822085b70efc16d4263877e098a029c3bf00a501de1df807682c30efc0b041e9877e07a2216c3bf085910961df8520862b0efc18a43ab877e0eaa02ac3bf00a90d461df8350882f0efc20b40e3877e038a0acc3bf02b10fae1df83ea81d70efc0754383877e0e0a210c3bf0b8105961df816488370efc2554415877e) (q (ReplayFast.packedGroup 6 0xabc649812f00d20e2c108819080d3182429840678da22c6c58e84f909f630c41418aef02360512032c2df00ce2c6c10984f709f21974034405f806e00b403782e705e2017c0d681e70da2197434481cb00c9017e173802d003a1eac0078017000e07cc4318321010100de016801d0f56003c00b83db006e017c15b8e1305ce01d400381f30103004c6e84075801e054c0168037002e0f6c02f82b7055a28dc70982e70c5600743d5806d00de06b40f382831e0a05047668603023202bc171405f802e24ec4a584030f321d3402f8007035e0bcc797405f896e253c17a8ed6806f003c5ef4013826a03140098160801f003c5c584dc801f017c016801d0f56069c036806f002e2e2c01b81ad061a019c0d7800f02fe0604045813f05260f2c03a80f103e628f46fc4075802e252c5f08940801f00dc02f830d035a003c016801d0f5602040e78195083a23c403a8489082a1002040c05f006e0c3400e80a70b2602ac06284a900f60202053c03700be0c3403381af035a069c00e80170172031416683cb0292029c13881f28173005c2dd8b068157017c01b830d00ce0aa40a94037805a00743d5806d00de02ac062845f006e138c02540ab971623c405580b9044e2e6205cc8f1015600b400e87ab026a2e2c02f806d00de02e42568b988173069c2758e630d3e037c4c44081802e06b41e585bb01ed017e36a800700be00b4037801d0f560c1c040803f074a19740d38b8b017213e4733808319260a0c0a940b9805a01bc036814106de107409e80c506f50206016806f000e1b540408b8b01ba02e405e8393017e2c6c27c8bd30b2502fe0bd83f3128502f602f8b8b01ba1a141bf40b99716037405e405f805a01bc00386d50102069c12a80b90aa2017c05ec4b506fd017e00380bf00be250c0bd405f80be0b7c3048b1a80bf001c016801d0f5601b4037869917a602f432e8141005e0b840e5805f01cd02fe003801d008a1a241f8865d02a602f60a88218817300b403780070daa0204036801d05ae02e458d852f0a2201141f8815302a20c5c01e40b99a4a00b4036806f05ae001c36a80810172250c22e81528173079c1e54081834e01ec04080c5065502d613f827d03c5029e06280c701c6379c0a58cba8143055c0ad802e813f140427c802281371b441bc40998c8e18fc0534089878e05a2042c22d0045017e14b82ae80a72f2c3d340518666044c513404b8346186a011c57b006215d200dc9670b2e25aa00ac2a5006230aa007c295002e026c654400380a6014401180031b3629ec025800f17060bfc1068a6c801f014402580150006353c00780230036081453d86e3020e005c47981bf0382080c02980890012001c37783731de603ec11c83f50432017c03182668097001c001800f00360814011805300a229ec73c8c63040607546a786e3037e07046cd8089002e002412480df003e096c2da8b83075e027c61c817b09de053200dc0031a9e014c04480510046003c00b8af5089e006c03581ff009602fc45582ff14f616d45c18e79023211341db846902aa0564221406b837e07d40ce401b8006353c0288023001e005c0f685ab0035014e0288023001e000c00b805300d6353c0f685ab064e006e6608af500363b4c64c406b8046119a029c79d00d50146042800f0006353c3718051002e006a028c1cd0132008c0018153002e23cc007826b01120f0c102805b00a6168476287330df2014204cc0230006054c00b88f30522026417d81068113000c2e44085804629ea029c01711e6028402d81530b92171c0f683c30d7e0b1c06086f30dee1cb43a4824b040e087c1894051813202f2027c4e30dd1008e36b800f0006005c0048d4f09da16042e385ab0a3a008c02786e300a2124c64c81bf017101460018d4f001e013c371802309da160400b80090dae171c2d5851d0b5e17246cd851902d21cdc17f8ec90faa179c0b181a50755013e01184ed0006160400b80090dae171c2d5851d0b5e17246cd800f000e020c0e08eb3037e17940278203124a2bd408b8f1905320dfa027c0030b02001c276801700121b5c2e385ab0a3a003c6cd80831d6617946a78f331a9a115402781a508c1013e00186d70b8e16ac603804f1a9a008c2d7802f02e6021409d8f03048205641bf402380061b5c2e385811b36003c01180830a5e2c6c733814f0405008e27680030b02005c00486d70b8e16ac28e85c9001e001c01183cf1d9239e40bf8177022201443848e6702ba001462d810480a300241028af51e3209ba011c0031a9e003c3718581002e1b5c2e385af1b36001c27d852f03fe081422788ab15ea02d462d802313120cea011c003002e0a5c1348173034a1112007c003002e0024003802d015a1b5c6a78d9b09da16042e3818f0b562fa428e85e71d660f54011800d001e326413482cf00c1000e01880030159010e16082c3126d000e018802d07aa151c0ec80030ada00c401683d500a2010c1c640518062005c31f856d0dae00b41ea85470012047c0284003806200b41ea800702d6000c315803102ea0afa001c1670ada00c401683d50a8e16bc2d58c2300a6000c04481c9079208f20b3c56d006200b41ea80170012001c0bb816702d63b240ba8c23091a000c006825d19be072411f41758c5615b436b85470062005c004818b0a1e0b6c121823e82d7) (ReplayFast.packedGroup 6 0x62c2a780a70c36088404180330382036c1854041809e00740468585005a01bc06280c70082010c22e86d909c601a403b81d712c1010e00b804112ce00b4046801f009e00744a887ab0786066c4b28e1306ca0b9c7248013048202d41b14041808202bc062804f003a02342c2802d00de031c22e86d909c601a403b81d7087d010604680af009e00741e1804107e201141738e13055a29da020c08d015e01041e180d501720ab453882ef1c250106062801f009e00742c283e3005a1eac03780c707860acc172813d014e026c210804104463a0c3e7845b08b20d7c27d86d1055e01a458d8ef51b02131c0eb8042815f003c04680af019300b400e87ab018e03140f784390c56013c1f18585003e0acc172809b0842097414b812902320abc77f81c1024502be046805f05ce00b4027801d07c616140c586d903361afc3d580c7018a137c00f83c3061604d4210811908c208fc148877d04a60d442058e1314fe0494553408181020d4a04dc01f005a031406382b3027a1072046c08d0522003c00f823e811b29ec0078c7b003e00b411f81c116e6007c016806f053e0ce4115801080bf090400fc387003200b403680c7018a01bc158808d0b1e06d412f805f003e039407683c306320b9c217404f815e03a4064809b009e07c4162802d00de0314063837f066202340c840af81d20a4405740e9803a0abc027809b036214bc011409586160acc04a40c981363ab4027c02d003a1eac31e8643001e013c22e843b0866085c1bf80e907620ebc1f5823f0a3a0a442a9404f801e00b400e87ab0c7a190c04d806d00de03140638017199e08d4079813f084203245b7804f01ea012c16c810b1bed03d601680c5018e146478c836b0705013e760837f009e1aac7a540f381e63b0412840f38aa237fc11f81a91d6502be11f800e813700fc06280c7005a01bc04d80af0c122c6c07981b100da090407a83f5041a0acc10780e318ed03d604d8609015e0fdc58d40f38cf2197433d837f0f060902057c0f5001d026e057860f0c0e00b406280c700da01bc00780f301ea0a4453d809b053503d6122823f0d0a0c0406740f3806a0d44071824107ea0912057cb8f0021027632e830107c900a626c8029057a02ba011c09d03e2008a04fcc0501e603d44e3402386e229ea00ac0150a82141c322809f0a06050c00840218a8e008401140858366151c01084731e920034136835d047e162404241098a8e00842bc410583163b1a010c52d047e141429680208207013413b40bf83ce19740d640bb8cb2195c29c83e2816b1b440c18f42806f14bc0d88447006e072c12b8d5315d21b8c16a82d681533a0c3ea8b730175029e159813d02c900be01780e5062102860508108813709942f184b51db9018e2d28c1480a315ac05340439532271454d8aa10c9a1b0c0954033816a09ca000c09b000e000401984a3126e241450780790646010a019c03308ad010e0318c48806708240198937056e27fa000c09b0912005c00080510276010c5168a2f07be040c1184043800200ce24e81dc8003005c1048043000200cc25182008067005c01940018086155410484890136068c36c80a909d600b422d8a21141e0fbc2488a27027600041ce40438412122404d81a3002e010c05f86d909d6116c1e183ef015228845178a0f1446285c36683230652168c1ab87630eca1db43d983a7070a16f2054c09b0346122436c84eb07de0f0c22d8209002e128c1df8a1d1262282450c8a110b2e02a2021c2090c6e010c251828e82070b9c738409b8206026c24389ab094e2882081c09b03d604140818918820b026c0f584a7020624da04dc10502221294089820b1436026c14640a98152043a089c111094a082422b410388ba040a088c105091226c408889ab092226bc089807b12320b2c32d89ab0daa269c1918117005a307c2fe83ef08b626a40c98b951359045e4d589a706461b5465188f907ba344a088c111022702fc16189188223041422e89b0820b122424f82eb0452196c48c83a902070b0c05f40fb8cf2130207bcaf102f613bc61c40f182be02b2074c32f0aa1039e6d78cf71b6635a407c8d8a81bf0bcc17881ae816700c4059409b8c16026a064c4330191036e76e81ba8187030c2654087810e0c7206cc6d1054d01de03b81aa8193061c0b740c19b6e35ac6df80d91b1902fe5a789348077042401d837c817b2d3c4d182b912d502e61568a7c815f0adc493403b8076145c12240ab87fe0b8a053c62b0ae2036a045c01d00ff00c403c40758dae3a7c22240558ad60152034c07b034608d2033c5ad0b5e3bec63740658c5603a2013c6d10f3a040c0138c3080bf01fc21c80c8806f179c01f8618801f00dc007805f003a005c1e6810716320f642cd8de10aae024c13582f10239017e0328007006e017c0338309005a00743d5800f002e01d40f9808b078601a2045c19b002e384c5558081892e305203ac02d026a001c0378017056e0a8c28480750786085c21080810896022c4ce899912aa16943e38c151d4e1ebc0b689950e5a093c1b5820706cd022e0b8848905020dac798408181aa04344bd4075800e14246e880698f8209d2033c01700cd019602f8037002e019418680679b42142415b81f280cb0b8c3688037005a00743d5806d00de03140638065060e19740a0842100ce))) (q (ReplayFast.packedGroup 6 0x1cc026801f005636e46df8025008e012427384e91b7a29ec16e866d0d0e02f200fc021001600e4039807915ea0a440148065005607ec1f18345008e01340248db31a6e007c6cb839f04fe19c405c896a803f028400f8c531d06110c1e9402b804a002c00180e0805300841a2800b007201cc03c81fb009201340238db30c72024c277827f0a3602846cb4021801600e457a82910042041a013c00b000602aa012c00b00f207ec01c8073009a0d24083800b00f207ec01c8073009a0d2457a829100430194286401f98a6039c2c58c37068a35ac67c8dbf01f23632003c00701c1005e00b8436803b067c00bc1070062005c36b8445002b00440188e9f0a32051a009c0351bbe354a001c01700f200c400984450da6000c00a82e7035a007412240158026005c03c8031088a1afc00a805b000600a41e6805d11e5007600b803115ea353c03580158116005200dc21705c5005622480138026005c03c803115ea0fb436d85c718de3b02009c01700fe1722007c1711201002e1718007800e002c31f8013000d002e0078007001602b4007c007001e004e21485e2801f003c00386a904061ac43158f33003a001c315850c801718ac0c74007801e00b400880070852003c00b80130016131c09684c305d20ef420c846b08ee016436e8637002a08b424084d7082604c41cd834d067a0a1400d812118be035c00f401d845a2ab200ac4290022004c2448007078600541cc400b8022001c214800b0022001c21484c6802b0b240b8897e801710c400540139dde0042005c4c305a2198c23a4007802602b4003800b0d62004c017800f002e063c5f2803f09c22ce41208bad01e1002e003863d005e002c003860b0da210a407580590482196c32e80fb019d004e0038429001e2fbc00a860b003a004c230401d81460152009c00f17de007400a80130852080c0108455042e001c30586090da213847a38139026d008602b83b5066e0cd40134015800e0054009800f000e10a410182050a5e119c0108ef300ae0ed42b180590cfe0dfa010c01d08520eb422a401d801e2ce2009c4290bc618f4003c01d002610a42338013001e00bc0568bef004a001c73c8b73007607540e9802118fa081423981bf00560c04061868880572e0c1d780f6802700943158be50026137c05d8283005e003c59c808501e100960198419005e003c53d818f0da202745f7802b0176004c123850d087a08b419e82031e661204209834d09ae00940688e36806700f40038032807b01040178a7b001e2ce401e8301000e01ec2148441044a0a72020c0410852004c0664041805e10a4007801708c201040c78bef0055010606c8edd17ca2dcc0158108806710a434787a3065900be019802f08520f0c00380450da20e4c244804102e203540ee83d10506004c028404185ce02fc1f24033885200bc02280071246182c03d83c300860354020804b17be00cc31583cb0b3603ac2d08c14808700bc02280070c160f0c02180df056e05c4793849b1241010e214802f008a001c305807b001e005c02189c9035e24742cd84088087001c305807b0da20f0c793849f05ce0bdc0f380bf00861a342668b8703162cbc1d9404b81be13f2022c02f0852005c00383cd00522c6418f80df00520bdc5a340439276065c48e4041813e118a019c429002e01c2017c017005e10a40cd803300822abc5598c7f14dd01060198017005e07cc214819b078602dc17c810d010100ce214802f0336005c5838a43149215a42d28a32805f00cc21483c3002e010415b82f1061e26744d0802f02e1010615b803305fa167c21483c3002e1b1408681dd01aa0f34411862b0dc6266402083411d4e30543dc87b1132a05b449187750f5a17ec4c584b102020c24798835f1e7a02244c380ff07620ebc05840418b4a2552019c429078600cc15b8949096e0bd40b84033856e253a017c3c30342018c24e8958805b068c21480ca803f02943bd860c803b10a410b401381461612007c02d00de0314063800f01a608d2007c08d0082003c062801f009e007401687ab00da01bc0f080c70026116401781350096108410b83a30066038c1bb841d05120c1420a8043050a142c6f24043867e146c0e88cf880670234020800f042e013c01983af090605ea019c02f005a0234009804f003a010407782910efa01bc3d5806d009610c431b8032805f0234027801d0026116402080c5003e0f8c01687ab0c6e01b4063802f0da20a0c2a78103014e098c73e8431006709e403e850d068a0302017c04f003a116400783e3005a1eac00f806d00de0314063803301c610e40218087060a00bc22187d501520324186402f886200bc2614043818e0314016804f003a0f8c01980e30f56007c04d841d04c60c2c0bf823304f500be18d836b042d004e0468041001e013c00e802d0f560664368802f098e11842fc801f005a01b403780c5018e04d400981590436023c22980f5097900be0468041001e013c00e81990da211841f1802d0f5601b403780c5018e186c019802f03ae010c022402f88a217c40174033805a00743d5804f006602540774045861a13c2021c05f005a01bc036801d0f56031c30d808d0082003c02781990da20c2c06483d2801f031400f804f003a16141f1802d0f5601b403780c7002e0fbc22e86d908b603f4271800f00d2) (q (ReplayFast.packedGroup 4 0x184005800f0166151c00185af00263d2400680090ada14b40e380008013002414540018026003c1f683c30b5e08fc122858f18f20b9c64c80010039002e0018015001e0ebc2e440018002002c70980971361003e002801300c2037411f801300060f54033800f0a5a151c3c4801b0db6041411b400f8b8e1b6c00d4005802608740f28215000616bc10e801303ca005c1ea85c9000a003a00bc0171926007c36b821d0026000c1ea806707d207dc3378132800b151c74b852d000a002200fc0170026324c0078003002e0f547798127020d005e06e821d1d7e154433383ed165e3c7c00b801300a500760018c11195a005c08383471955005e116801e802b2ab400e401380060064009814700620ebc2db8aad002d004e00a801a801f004c232400b8016003a00fc00b00e9002604c800b0011004e00f80250016000c01c8073089e0a4401080ab0a5e011c024800b001213a422e8a7b00460b7408a80131ac100860058079007201cc015844f003e14f41488037022a008404883d28043002c148803900e6007c2278079006e04540c4802708b629ea00fc00b004a009c00f807903f6138c6ed8daf072e378200fc021001600e4039804d00f207ec57a8291003e36fc0148065005634dc6d28427004e11741e940298016000c05580390016) (ReplayFast.packedGroup 0 0x105c6001c00840018032000c1ea800100261032000c0050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21734 : (runProg 6 (evenMask 217) (s21734,get4 s21734 0) p21734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s21734 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1019 u88 88),Z5240,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2084,(R Z6696 u118 118),Z2084,Z2084⟩,⟨Z2990,(R Z7737 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z201 1),(R Z4340 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1302 28),(R Z5530 u90 90),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2343,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2343,Z2343⟩,Z3216⟩,⟨⟨Z503,Z4780,Z503,Z503⟩,⟨Z1535,(R Z6022 u118 118),Z1535,Z1535⟩,⟨(R u113 Z2530 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R (R Z5018 u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1930 38),Z6252,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2700,(R Z7450 u98 98),Z2700,Z2700⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R Z4104 u76 76),Z35,Z35⟩,⟨Z1082,Z5297,Z1082,Z1082⟩,⟨Z2144,Z6739,Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z7765 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4408 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5571 u90 90),Z1393,Z1393⟩,⟨Z2364,(R Z6935 u70 70),Z2364,Z2364⟩,(R u127 Z3249 127)⟩,⟨⟨(R u28 Z579 28),(R Z4914 u76 76),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z7143 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5055 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1946 38),(R (R Z6350 u24 24) u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2806,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2806,Z2806⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5335 u90 90),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2181,Z6784,Z2181,Z2181⟩,⟨Z3108,Z7839,Z3108,Z3108⟩⟩,⟨⟨(R Z378 u24 24),(R Z4564 u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5650,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2397,(R Z6984 u70 70),Z2397,Z2397⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),(R Z4944 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R Z6116 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3613⟩,⟨⟨Z903,(R Z5103 u90 90),Z903,Z903⟩,⟨Z2029,Z6416,Z2029,Z2029⟩,⟨(R Z2884 u24 24),(R (R Z7540 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨Z158,(R Z4274 u100 100),Z158,Z158⟩,⟨Z1280,Z5410,Z1280,Z1280⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6844 u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z441 65),Z4698,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z5968,Z1496,Z1496⟩,⟨(R Z2479 u44 44),(R (R Z7020 u70 70) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3318⟩,⟨⟨(R Z718 u70 70),(R (R Z4972 u76 76) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u38 Z1873 38),Z6192,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2670,(R Z7270 u118 118),Z2670,Z2670⟩,Z3651⟩,⟨⟨Z970,(R Z5198 u100 100),Z970,Z970⟩,⟨(R u38 Z2045 38),Z6578,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5270 u100 100),Z1025,Z1025⟩,⟨Z2110,(R Z6712 u118 118),Z2110,Z2110⟩,⟨Z3002,(R Z7741 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4356 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5547 u90 90) u100 100),Z1341,Z1341⟩,⟨Z2348,(R Z6893 u70 70),Z2348,Z2348⟩,(R Z3225 u118 118)⟩,⟨⟨(R Z510 u90 90),(R Z4789 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6032 u70 70),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z7118 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u79 Z752 79),(R Z5037 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1934 38),Z6264,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,Z5307,Z1086,Z1086⟩,⟨Z2154,Z6747,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z7769,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4415 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1398 28),(R Z5579 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2375,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2375,Z2375⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z621 15),(R Z4921 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1770,(R Z6086 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R Z7168 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5065,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1999,(R (R (R Z6364 u24 24) u88 88) u98 98),Z1999,Z1999⟩,⟨(R u63 Z2826 63),(R (R (R Z7524 u24 24) u88 88) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4200 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R Z5339 u90 90),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3119 u92 92)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4576 u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1465,(R Z5772 u100 100),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6994 u70 70) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z688,(R Z4948 u76 76),Z688,Z688⟩,⟨Z1824,Z6136,Z1824,Z1824⟩,⟨(R u113 Z2632 113),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨(R Z914 u90 90),(R Z5112 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z2033 38),(R Z6540 u98 98),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7545 u24 24) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3866⟩⟩,⟨⟨⟨Z164,Z4290,Z164,Z164⟩,⟨(R Z1286 u90 90),(R (R Z5424 u87 87) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6849,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3175⟩,⟨⟨(R u65 Z450 65),Z4718,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1501 32),Z5978,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u108 Z2498 108),(R (R Z7039 u24 24) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3351⟩,⟨⟨(R Z722 u70 70),(R (R Z4977 u76 76) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1911,Z6200,Z1911,Z1911⟩,⟨Z2680,(R (R (R Z7310 u24 24) u88 88) u98 98),Z2680,Z2680⟩,Z3672⟩,⟨⟨(R u28 Z979 28),Z5207,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2049,(R Z6594 u118 118),Z2049,Z2049⟩,⟨(R u113 Z2952 113),Z7587,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4062 u76 76) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1069,Z5285,Z1069,Z1069⟩,⟨Z2130,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2130,Z2130⟩,⟨Z3012,(R Z7750 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u38 Z251 38),(R Z4376 u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1355,(R Z5560 u90 90),Z1355,Z1355⟩,⟨(R u38 Z2353 38),(R Z6906 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z550 79),(R Z4860 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6040 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z7129 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),(R Z5041 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1938 38),(R Z6288 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2750 u118 118),(R (R Z7498 u24 24) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,Z5312,Z1096,Z1096⟩,⟨(R u108 Z2163 108),(R Z6754 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3061 127),Z7793,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4458,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1402 28),(R Z5584 u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2381,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2381,Z2381⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z633 15),(R Z4930 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1788,(R (R Z6094 u70 70) u118 118),Z1788,Z1788⟩,⟨(R (R Z2593 u98 98) u118 118),Z7185,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5069,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2006,(R (R Z6376 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7529 u24 24) u88 88) u98 98) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4238,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5356,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2219 108),(R (R Z6800 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3137 63)⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4636,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1479,Z5850,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7000 u70 70) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z692,(R (R (R Z4952 u76 76) u87 87) u90 90),Z692,Z692⟩,⟨Z1831,(R Z6164 u118 118),Z1831,Z1831⟩,⟨(R u113 Z2636 113),Z7247,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨Z2037,(R Z6556 u98 98),Z2037,Z2037⟩,⟨Z2912,(R (R (R Z7550 u24 24) u88 88) u118 118),Z2912,Z2912⟩,Z3878⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4302,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z1291 28),(R Z5509 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2318,Z6856,Z2318,Z2318⟩,Z3196⟩,⟨⟨Z471,(R Z4735 u76 76),Z471,Z471⟩,⟨(R u32 Z1511 32),Z5996,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2516 49),Z7071,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3372⟩,⟨⟨(R u15 Z735 15),(R Z4984 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z6222,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2688,(R Z7322 u98 98),Z2688,Z2688⟩,Z3683⟩,⟨⟨Z986,(R Z5223 u90 90),Z986,Z986⟩,⟨Z2066,Z6616,Z2066,Z2066⟩,⟨(R u113 Z2958 113),(R Z7693 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4092 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,Z5292,Z1074,Z1074⟩,⟨Z2136,(R Z6728 u70 70),Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R Z7755 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4396 u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1388 u92 92),(R Z5567 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2358,(R (R Z6915 u70 70) u118 118),Z2358,Z2358⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),(R Z4904 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z7134 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R u15 Z763 15),(R Z5051 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1942 38),(R Z6310 u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2768,(R (R Z7514 u24 24) u88 88),Z2768,Z2768⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4170,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z5328 u90 90),Z1107,Z1107⟩,⟨Z2172,(R (R Z6765 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u28 Z3086 28),Z7804,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z366,Z4498,Z366,Z366⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5615 u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2390,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2390,Z2390⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4937 u76 76) u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),Z6102,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2606 49),Z7193,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3560⟩,⟨⟨Z887,(R Z5078 u100 100),Z887,Z887⟩,⟨Z2024,(R (R Z6400 u24 24) u88 88),Z2024,Z2024⟩,⟨Z2860,(R (R Z7535 u24 24) u88 88),Z2860,Z2860⟩,Z3831⟩⟩,⟨⟨⟨Z139,(R Z4258 u90 90),Z139,Z139⟩,⟨Z1259,(R Z5381 u100 100),Z1259,Z1259⟩,⟨(R u108 Z2271 108),(R Z6839 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z426 1),Z4672,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z5956 u70 70),Z1490,Z1490⟩,⟨(R Z2475 u44 44),(R Z7012 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨Z707,(R (R Z4965 u76 76) u87 87),Z707,Z707⟩,⟨(R Z1840 u44 44),Z6174,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2665,(R (R Z7255 u98 98) u118 118),Z2665,Z2665⟩,Z3641⟩,⟨⟨(R Z965 u87 87),Z5175,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u38 Z2041 38),(R (R Z6564 u98 98) u118 118),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2926 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4314 u87 87) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1298,(R Z5518 u90 90),Z1298,Z1298⟩,⟨Z2330,Z6873,Z2330,Z2330⟩,Z3209⟩,⟨⟨Z481,Z4751,Z481,Z481⟩,⟨(R u32 Z1515 32),Z6006,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2526 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3397⟩,⟨⟨(R u79 Z744 79),(R Z4989 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1925 38),Z6232,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2696 u100 100),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3697⟩,⟨⟨Z1006,(R Z5230 u90 90),Z1006,Z1006⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6666 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2981,(R Z7710 u118 118),Z2981,Z2981⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5245,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2089,(R Z6702 u118 118),Z2089,Z2089⟩,⟨Z2992,(R Z7738 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),(R Z4344 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1303 28),(R Z5531 u90 90),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2344,(R Z6890 u70 70),Z2344,Z2344⟩,Z3219⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4781,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,(R Z6024 u118 118),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨(R u79 Z749 79),(R (R Z5019 u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1931 38),(R Z6254 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2707 49),(R (R Z7451 u98 98) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4106 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,Z5302,Z1083,Z1083⟩,⟨Z2145,Z6742,Z2145,Z2145⟩,⟨Z3042,(R (R Z7766 u98 98) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z309 15),(R Z4412 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5573 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u38 Z2365 38),(R (R Z6936 u70 70) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u28 Z582 28),(R Z4917 u76 76),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u38 Z1723 38),(R Z6070 u70 70),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),(R Z7150 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R u79 Z786 79),(R Z5056 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R (R Z6352 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4190,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5336 u90 90),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R Z2187 u98 98),Z6790,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u108 Z3109 108),Z7850,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4568 u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5764 u100 100),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2398 u102 102),(R (R Z6990 u70 70) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),(R Z4945 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1819,Z6128,Z1819,Z1819⟩,⟨(R u113 Z2622 113),(R (R Z7208 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩,⟨⟨(R Z911 u90 90),(R (R Z5105 u90 90) u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2030,(R Z6444 u118 118),Z2030,Z2030⟩,⟨Z2891,(R (R Z7542 u24 24) u88 88),Z2891,Z2891⟩,Z3849⟩⟩,⟨⟨⟨Z159,(R Z4276 u100 100),Z159,Z159⟩,⟨(R Z1282 u90 90),Z5412,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6845 u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z446 65),Z4708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z5970,Z1497,Z1497⟩,⟨(R u108 Z2491 108),(R Z7021 u70 70),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3320⟩,⟨⟨(R Z719 u70 70),(R (R Z4974 u76 76) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u38 Z1874 38),(R Z6194 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2671,(R Z7292 u118 118),Z2671,Z2671⟩,Z3652⟩,⟨⟨(R u28 Z972 28),Z5200,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u38 Z2046 38),Z6580,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2943 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R Z5272 u100 100),Z1048,Z1048⟩,⟨Z2115,(R Z6713 u70 70),Z2115,Z2115⟩,⟨Z3003,(R Z7744 u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z238 65),(R Z4360 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1343 28),(R (R Z5548 u90 90) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u38 Z2350 38),(R (R Z6899 u70 70) u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3226⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4822 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6034 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),(R Z7126 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R u79 Z753 79),(R Z5038 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1935 38),Z6272,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4120 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z5308,Z1093,Z1093⟩,⟨Z2155,Z6748,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z7776,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4416 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5581 u90 90),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2377,(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),Z2377,Z2377⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4923 u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1772,(R Z6088 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2569 113),Z7169,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3531⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R Z6366 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u127 Z2834 127),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4202,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5342 u100 100),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2214 u44 44),(R (R Z6797 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3124⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4580 u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1470 u31 31),(R Z5783 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6997 u70 70) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨Z689,(R Z4949 u76 76),Z689,Z689⟩,⟨Z1825,Z6140,Z1825,Z1825⟩,⟨(R u113 Z2633 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R Z915 u90 90),(R Z5113 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z2034 38),(R Z6542 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7546 u24 24) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3868⟩⟩,⟨⟨⟨Z165,Z4294,Z165,Z165⟩,⟨Z1287,(R (R Z5427 u87 87) u90 90),Z1287,Z1287⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u65 Z452 65),Z4720,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1502 32),Z5988,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2504,Z7042,Z2504,Z2504⟩,Z3352⟩,⟨⟨(R Z723 u70 70),(R (R Z4978 u76 76) u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1912,Z6210,Z1912,Z1912⟩,⟨Z2682,(R (R Z7311 u24 24) u88 88),Z2682,Z2682⟩,Z3677⟩,⟨⟨Z980,(R (R Z5208 u87 87) u90 90),Z980,Z980⟩,⟨Z2050,(R Z6596 u118 118),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z7591 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3992 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4064 u76 76) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u87 87),Z5288,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2133,(R (R Z6721 u70 70) u98 98),Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R Z7751 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4384 u90 90) u100 100),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1356,(R Z5561 u90 90),Z1356,Z1356⟩,⟨Z2354,(R (R Z6907 u70 70) u98 98),Z2354,Z2354⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z551 79),(R Z4864 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6042 u70 70),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2540 113),(R Z7130 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3467⟩,⟨⟨(R u15 Z760 15),(R Z5042 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1939 38),Z6292,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2756 38),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1097 u24 24),(R (R Z5313 u87 87) u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u108 Z2165 108),Z6755,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3062 127),(R Z7794 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4476 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 Z1404 28),(R Z5585 u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2384,(R (R (R Z6955 u24 24) u70 70) u88 88),Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),(R Z4933 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1789,(R (R Z6096 u70 70) u118 118),Z1789,Z1789⟩,⟨Z2594,(R (R Z7188 u24 24) u88 88),Z2594,Z2594⟩,Z3542⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5072,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R (R Z6380 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u127 Z2849 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4240,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z5378 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2224 108),(R (R Z6803 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3139 63)⟩,⟨⟨Z406,Z4640,Z406,Z406⟩,⟨Z1480,Z5864,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7006 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,(R (R Z4959 u76 76) u87 87),Z694,Z694⟩,⟨Z1834,Z6166,Z1834,Z1834⟩,⟨Z2645,(R Z7248 u98 98),Z2645,Z2645⟩,Z3633⟩,⟨⟨Z951,(R Z5153 u100 100),Z951,Z951⟩,⟨Z2038,(R Z6558 u98 98),Z2038,Z2038⟩,⟨(R u49 Z2914 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4306,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z1292 28),(R (R Z5511 u90 90) u100 100),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2319,(R Z6861 u118 118),Z2319,Z2319⟩,Z3200⟩,⟨⟨Z472,(R (R Z4737 u76 76) u90 90),Z472,Z472⟩,⟨(R u32 Z1512 32),Z5998,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2517 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3392⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4986 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1920 u102 102),(R Z6226 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2691,(R (R Z7400 u24 24) u88 88),Z2691,Z2691⟩,Z3684⟩,⟨⟨(R u28 Z990 28),(R (R Z5225 u90 90) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2076,(R Z6622 u118 118),Z2076,Z2076⟩,⟨Z2961,(R (R Z7695 u98 98) u118 118),Z2961,Z2961⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4096 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u87 87),Z5294,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2141,(R (R Z6729 u70 70) u118 118),Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R Z7758 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4400 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1389 u92 92),(R Z5568 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u38 Z2359 38),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z562 u76 76),(R Z4905 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6052 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5052 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1943 38),(R Z6312 u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2769 38),(R (R Z7515 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4174,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z5330 u90 90) u100 100),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u108 Z2174 108),Z6776,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3099,(R Z7817 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z375,Z4506,Z375,Z375⟩,⟨(R u28 Z1408 28),Z5630,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2393,(R Z6960 u70 70),Z2393,Z2393⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4938 u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),Z6104,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2608 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3561⟩,⟨⟨Z888,Z5081,Z888,Z888⟩,⟨Z2025,Z6408,Z2025,Z2025⟩,⟨Z2871,(R (R Z7536 u24 24) u88 88),Z2871,Z2871⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4260 u90 90),Z141,Z141⟩,⟨Z1273,Z5395,Z1273,Z1273⟩,⟨(R u108 Z2274 108),(R Z6840 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z5958,Z1491,Z1491⟩,⟨(R Z2476 u44 44),(R (R Z7014 u70 70) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z709,(R (R Z4966 u76 76) u90 90),Z709,Z709⟩,⟨(R Z1843 u44 44),(R (R Z6178 u24 24) u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2666,(R Z7256 u98 98),Z2666,Z2666⟩,Z3642⟩,⟨⟨(R Z966 u87 87),(R Z5194 u90 90),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z2042 38),(R Z6566 u98 98),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2927 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4316 u87 87) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z1299 28),(R Z5519 u90 90),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2338,(R Z6881 u118 118),Z2338,Z2338⟩,Z3210⟩,⟨⟨Z483,(R Z4758 u100 100),Z483,Z483⟩,⟨(R u32 Z1516 32),Z6008,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2527 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3399⟩,⟨⟨(R u79 Z745 79),(R Z4990 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1927 38),Z6236,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2697 u100 100),(R (R Z7410 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3704⟩,⟨⟨Z1012,(R Z5231 u90 90),Z1012,Z1012⟩,⟨(R Z2080 u102 102),(R Z6668 u118 118),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2984,Z7727,Z2984,Z2984⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5248 u100 100),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2107,(R Z6704 u118 118),Z2107,Z2107⟩,⟨Z2994,(R (R Z7739 u98 98) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z232 65),(R Z4348 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1304 28),(R (R Z5543 u90 90) u100 100),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2345,(R (R Z6891 u70 70) u98 98),Z2345,Z2345⟩,Z3222⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4783,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1546,Z6026,Z1546,Z1546⟩,⟨(R u113 Z2532 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3432⟩,⟨⟨(R u79 Z750 79),(R Z5029 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1932 38),(R Z6256 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2719 49),Z7458,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z5303,Z1084,Z1084⟩,⟨Z2146,Z6745,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R Z7767 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4413 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 Z1396 28),(R Z5575 u90 90),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u38 Z2366 38),(R Z6937 u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z587 u44 44),(R Z4918 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1736,(R Z6072 u70 70),Z1736,Z1736⟩,⟨(R u49 Z2549 49),Z7159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R u79 Z788 79),(R Z5059 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R (R Z6359 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4192,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z5337 u90 90),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2189,(R Z6791 u118 118),Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R Z7852 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z386,(R Z4572 u100 100),Z386,Z386⟩,⟨Z1447,(R Z5765 u100 100),Z1447,Z1447⟩,⟨(R Z2399 u102 102),(R (R Z6992 u70 70) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z660 79),(R Z4946 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R Z6132 u98 98),Z1821,Z1821⟩,⟨(R u113 Z2623 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩,⟨⟨(R Z912 u90 90),(R Z5108 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z2031 38),Z6532,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2902,(R (R Z7543 u24 24) u88 88),Z2902,Z2902⟩,Z3855⟩⟩,⟨⟨⟨Z160,Z4282,Z160,Z160⟩,⟨(R Z1283 u90 90),Z5413,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6846 u98 98) u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z447 65),Z4710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R Z5974 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2494,(R (R Z7032 u70 70) u118 118),Z2494,Z2494⟩,Z3324⟩,⟨⟨Z720,(R (R Z4975 u76 76) u90 90),Z720,Z720⟩,⟨(R u38 Z1875 38),(R Z6196 u98 98),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2673,(R Z7297 u98 98),Z2673,Z2673⟩,Z3654⟩,⟨⟨Z974,Z5203,Z974,Z974⟩,⟨Z2047,Z6586,Z2047,Z2047⟩,⟨(R u113 Z2946 113),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4058 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R Z5273 u100 100),Z1057,Z1057⟩,⟨Z2125,(R Z6714 u70 70),Z2125,Z2125⟩,⟨Z3005,(R (R Z7746 u98 98) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z239 65),(R Z4372 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1345 28),(R (R Z5549 u90 90) u100 100),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2351,(R Z6900 u70 70),Z2351,Z2351⟩,(R Z3227 u118 118)⟩,⟨⟨Z512,(R Z4824 u90 90),Z512,Z512⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6036 u70 70),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z7127,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R u79 Z754 79),(R Z5039 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1936 38),Z6280,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2744 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1094,Z5309,Z1094,Z1094⟩,⟨Z2156,Z6749,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z7779,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4420 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5582 u90 90),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2378,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2378,Z2378⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z630 15),(R Z4924 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1773,(R Z6090 u70 70),Z1773,Z1773⟩,⟨(R u113 Z2571 113),(R Z7172 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5067,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R (R Z6368 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u127 Z2837 127),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4214 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5348,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u108 Z2217 108),(R (R Z6798 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4630,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1471 u31 31),(R Z5787 u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6998 u70 70) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z690,(R Z4950 u76 76),Z690,Z690⟩,⟨Z1828,Z6148,Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z7216,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨Z917,(R Z5114 u90 90),Z917,Z917⟩,⟨Z2035,(R Z6544 u98 98),Z2035,Z2035⟩,⟨(R Z2910 u88 88),(R (R Z7548 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3874⟩⟩,⟨⟨⟨Z173,Z4298,Z173,Z173⟩,⟨(R u28 Z1289 28),(R (R Z5429 u87 87) u90 90),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2304,(R Z6854 u118 118),Z2304,Z2304⟩,Z3194⟩,⟨⟨Z455,Z4726,Z455,Z455⟩,⟨(R u32 Z1503 32),(R Z5992 u98 98),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2509 49),Z7052,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3357⟩,⟨⟨(R u15 Z728 15),(R Z4979 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1913,Z6212,Z1913,Z1913⟩,⟨Z2684,(R (R Z7317 u24 24) u88 88),Z2684,Z2684⟩,Z3680⟩,⟨⟨(R u28 Z984 28),(R (R Z5212 u87 87) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2064,Z6598,Z2064,Z2064⟩,⟨(R u113 Z2955 113),(R Z7632 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3994 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u87 87),Z5289,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2134,(R Z6722 u70 70),Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R (R Z7752 u98 98) u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z261,(R Z4389 u90 90),Z261,Z261⟩,⟨Z1361,(R Z5562 u90 90),Z1361,Z1361⟩,⟨(R u38 Z2356 38),(R Z6908 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z555 79),(R Z4865 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z6044 u70 70),Z1659,Z1659⟩,⟨Z2541,(R Z7131 u98 98),Z2541,Z2541⟩,Z3488⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5047 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1940 38),(R (R Z6296 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2761 38),(R (R Z7500 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1098 u24 24),(R Z5325 u87 87),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u108 Z2166 108),Z6761,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3063 127),Z7795,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z349 u87 87),Z4482,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5586 u90 90),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2386,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2386,Z2386⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R Z4935 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z6098 u70 70),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z7191,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3543⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5074 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R (R Z6390 u24 24) u88 88),Z2009,Z2009⟩,⟨(R Z2855 u87 87),(R (R Z7532 u24 24) u88 88),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4242,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z5379 u100 100),Z1236,Z1236⟩,⟨Z2241,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2241,Z2241⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z414 1),Z4646,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R Z5915 u98 98),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7007 u70 70) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z695,(R (R Z4962 u76 76) u87 87),Z695,Z695⟩,⟨Z1837,Z6168,Z1837,Z1837⟩,⟨Z2647,(R Z7249 u98 98),Z2647,Z2647⟩,Z3637⟩,⟨⟨Z952,(R Z5156 u100 100),Z952,Z952⟩,⟨Z2039,(R Z6560 u98 98),Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4308,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1296,(R Z5514 u90 90),Z1296,Z1296⟩,⟨Z2326,Z6866,Z2326,Z2326⟩,Z3201⟩,⟨⟨Z475,(R Z4747 u76 76),Z475,Z475⟩,⟨(R u32 Z1513 32),Z6002,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2524 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩,⟨⟨(R u79 Z742 79),(R Z4987 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),(R Z6228 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2694 u100 100),(R (R Z7404 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3686⟩,⟨⟨Z999,(R Z5227 u90 90),Z999,Z999⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6624 u118 118),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2965,Z7701,Z2965,Z2965⟩,(R Z4010 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4098 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5295,Z1076,Z1076⟩,⟨Z2142,Z6731,Z2142,Z2142⟩,⟨Z3018,(R Z7763 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z268,(R Z4404 u90 90),Z268,Z268⟩,⟨(R Z1390 u92 92),(R Z5569 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u38 Z2362 38),(R Z6921 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u28 Z568 28),(R (R Z4907 u76 76) u90 90),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6062 u70 70) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R Z7136 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5053 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1944 38),(R Z6342 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2770 38),(R (R Z7518 u24 24) u88 88),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5332 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2175 108),(R (R Z6779 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3100 108),(R Z7828 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4558 u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u28 Z1410 28),Z5637,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2395 u102 102),(R Z6970 u70 70),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z656 79),(R Z4939 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z6108,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2609 49),(R (R Z7204 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3589⟩,⟨⟨Z889,Z5086,Z889,Z889⟩,⟨Z2027,(R Z6412 u98 98),Z2027,Z2027⟩,⟨Z2880,(R (R (R Z7537 u24 24) u88 88) u118 118),Z2880,Z2880⟩,Z3842⟩⟩,⟨⟨⟨Z146,Z4262,Z146,Z146⟩,⟨Z1274,Z5398,Z1274,Z1274⟩,⟨(R u108 Z2280 108),(R Z6841 u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z437 65),Z4678,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,Z5960,Z1492,Z1492⟩,⟨(R Z2477 u44 44),(R Z7015 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z3316 u96 96)⟩,⟨⟨Z713,(R (R Z4967 u76 76) u90 90),Z713,Z713⟩,⟨(R Z1844 u44 44),Z6182,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2667,Z7262,Z2667,Z2667⟩,Z3644⟩,⟨⟨Z967,Z5195,Z967,Z967⟩,⟨(R u38 Z2043 38),(R Z6568 u98 98),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2930 49),(R (R (R Z7562 u24 24) u88 88) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4320 u87 87),Z194,Z194⟩,⟨(R u28 Z1300 28),(R Z5520 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2340,Z6882,Z2340,Z2340⟩,Z3213⟩,⟨⟨Z484,Z4768,Z484,Z484⟩,⟨Z1518,Z6014,Z1518,Z1518⟩,⟨(R u113 Z2528 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3412⟩,⟨⟨(R u79 Z746 79),(R Z5001 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1928 38),(R (R Z6240 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2698 u100 100),Z7412,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3708⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5233 u90 90),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2081 u100 100),Z6670,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2986,(R Z7728 u118 118),Z2986,Z2986⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5269 u100 100),Z1023,Z1023⟩,⟨Z2108,(R Z6710 u118 118),Z2108,Z2108⟩,⟨Z2997,(R Z7740 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z233 65),(R Z4352 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,(R (R Z5546 u90 90) u100 100),Z1308,Z1308⟩,⟨Z2347,(R Z6892 u70 70),Z2347,Z2347⟩,(R Z3224 u118 118)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4785 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6030 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z7096,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3434⟩,⟨⟨(R u79 Z751 79),(R Z5032 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1933 38),Z6260,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R Z7459 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,Z5306,Z1085,Z1085⟩,⟨Z2153,(R Z6746 u118 118),Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R (R Z7768 u98 98) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4414 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1397 28),(R Z5577 u90 90),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u38 Z2368 38),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3252 127)⟩,⟨⟨Z618,(R Z4919 u76 76),Z618,Z618⟩,⟨Z1765,(R Z6080 u70 70),Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z7162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3527⟩,⟨⟨(R u79 Z793 79),(R Z5063 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1998,(R (R (R Z6362 u24 24) u88 88) u98 98),Z1998,Z1998⟩,⟨(R u63 Z2820 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4198 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z5338 u90 90),Z1141,Z1141⟩,⟨(R Z2211 u44 44),(R (R Z6793 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u108 Z3114 108)⟩,⟨⟨Z397,(R Z4574 u100 100),Z397,Z397⟩,⟨Z1464,(R Z5771 u100 100),Z1464,Z1464⟩,⟨(R Z2400 u102 102),(R (R Z6993 u70 70) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,(R Z4947 u76 76),Z671,Z671⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u113 Z2624 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨Z913,(R Z5111 u90 90),Z913,Z913⟩,⟨(R u38 Z2032 38),(R Z6536 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7544 u24 24) u88 88) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3861⟩⟩,⟨⟨⟨Z161,Z4286,Z161,Z161⟩,⟨(R Z1285 u90 90),Z5417,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6847 u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z449 65),Z4714,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z5976 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u108 Z2497 108),(R (R Z7036 u70 70) u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3325⟩,⟨⟨(R Z721 u70 70),(R (R Z4976 u76 76) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1891,Z6198,Z1891,Z1891⟩,⟨Z2678,(R (R Z7309 u24 24) u88 88),Z2678,Z2678⟩,Z3656⟩,⟨⟨(R u28 Z978 28),Z5204,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2048,Z6588,Z2048,Z2048⟩,⟨(R u113 Z2947 113),Z7584,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1058,(R Z5276 u100 100),Z1058,Z1058⟩,⟨Z2128,(R Z6716 u70 70),Z2128,Z2128⟩,⟨Z3008,(R Z7747 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R Z244 u70 70),(R Z4374 u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 Z1350 28),(R (R Z5550 u90 90) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2352,(R (R (R Z6903 u24 24) u70 70) u88 88),Z2352,Z2352⟩,(R Z3228 u118 118)⟩,⟨⟨(R u15 Z519 15),Z4831,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6038 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7128 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3464⟩,⟨⟨(R u79 Z755 79),(R Z5040 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1937 38),(R Z6286 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2745 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4134 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5311,Z1095,Z1095⟩,⟨(R Z2162 u44 44),(R (R Z6750 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),Z7783,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4454,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5583 u90 90),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2380,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2380,Z2380⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z631 15),(R (R Z4927 u76 76) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1774,(R Z6092 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2576 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3538⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5068,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R (R Z6370 u24 24) u88 88),Z2004,Z2004⟩,⟨(R u127 Z2840 127),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4226,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5350,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2218 108),(R (R Z6799 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z404 u88 88),Z4634,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1478,Z5832,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z691,(R Z4951 u76 76),Z691,Z691⟩,⟨Z1830,(R Z6162 u118 118),Z1830,Z1830⟩,⟨(R u113 Z2635 113),Z7226,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨Z922,Z5125,Z922,Z922⟩,⟨Z2036,(R Z6548 u98 98),Z2036,Z2036⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7549 u24 24) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3875⟩⟩,⟨⟨⟨Z179,Z4300,Z179,Z179⟩,⟨(R u28 Z1290 28),(R (R Z5430 u87 87) u90 90),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2316,Z6855,Z2316,Z2316⟩,Z3195⟩,⟨⟨Z459,Z4728,Z459,Z459⟩,⟨(R u32 Z1504 32),Z5994,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2515 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u15 Z732 15),(R (R Z4981 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z6220,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2686,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2686,Z2686⟩,Z3682⟩,⟨⟨(R u28 Z985 28),(R Z5222 u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2065,Z6600,Z2065,Z2065⟩,⟨(R u113 Z2956 113),(R Z7689 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4084 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u87 87),Z5291,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2135,(R Z6723 u70 70),Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R Z7753 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4392 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1381,(R Z5564 u90 90),Z1381,Z1381⟩,⟨(R u38 Z2357 38),(R Z6909 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z556 79),Z4879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z7133 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3489⟩,⟨⟨(R u15 Z762 15),(R Z5050 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1941 38),Z6307,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1100 u24 24),(R Z5327 u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2168,(R Z6762 u118 118),Z2168,Z2168⟩,⟨Z3071,(R Z7801 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z353,Z4490,Z353,Z353⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5610 u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2387,(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),Z2387,Z2387⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z646 79),(R Z4936 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R Z6100 u70 70),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z7192 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5076,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2010,Z2010⟩,⟨Z2859,(R (R Z7533 u24 24) u88 88),Z2859,Z2859⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4250,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5380 u100 100),Z1254,Z1254⟩,⟨(R u108 Z2269 108),(R (R Z6805 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z415 1),Z4648,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R Z5954 u70 70),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7009 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z703,(R (R Z4964 u76 76) u87 87),Z703,Z703⟩,⟨(R Z1839 u44 44),Z6172,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R Z7254 u98 98),Z2664,Z2664⟩,Z3639⟩,⟨⟨(R Z964 u87 87),Z5174,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2040,(R (R Z6562 u98 98) u118 118),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4310,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1297,(R Z5517 u90 90),Z1297,Z1297⟩,⟨Z2329,(R Z6867 u118 118),Z2329,Z2329⟩,Z3203⟩,⟨⟨Z478,(R Z4749 u76 76),Z478,Z478⟩,⟨(R u32 Z1514 32),Z6004,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2525 113),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3395⟩,⟨⟨(R u79 Z743 79),(R Z4988 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6230,Z1923,Z1923⟩,⟨Z2695,(R (R Z7408 u24 24) u88 88),Z2695,Z2695⟩,Z3688⟩,⟨⟨Z1000,(R Z5228 u90 90),Z1000,Z1000⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6646 u118 118),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2968,Z7708,Z2968,Z2968⟩,(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4100 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,Z5296,Z1081,Z1081⟩,⟨Z2143,(R Z6738 u98 98),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R (R Z7764 u98 98) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,(R Z4406 u90 90),Z300,Z300⟩,⟨(R Z1392 u92 92),(R Z5570 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u38 Z2363 38),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u28 Z573 28),(R Z4908 u76 76),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6064 u70 70) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z7142,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z767 15),(R Z5054 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1945 38),(R Z6344 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2773 38),(R (R Z7519 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4186,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z5333 u90 90),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u108 Z2178 108),(R Z6783 u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3105 108),(R Z7832 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4560 u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5648,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2396 u102 102),(R (R Z6982 u70 70) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3264⟩,⟨⟨(R u79 Z657 79),(R (R Z4942 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R (R Z6114 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩,⟨⟨Z902,Z5087,Z902,Z902⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨(R Z2883 u24 24),(R (R Z7538 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨Z152,Z4266,Z152,Z152⟩,⟨Z1277,Z5406,Z1277,Z1277⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6842 u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z440 65),Z4694,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨Z2478,(R Z7018 u70 70),Z2478,Z2478⟩,Z3317⟩,⟨⟨Z716,(R (R (R Z4969 u76 76) u90 90) u100 100),Z716,Z716⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨Z2668,(R Z7263 u118 118),Z2668,Z2668⟩,Z3649⟩,⟨⟨(R Z969 u87 87),Z5196,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z2044 38),Z6576,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2932 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4332 u87 87) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1301 28),(R Z5528 u90 90),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2342,(R Z6884 u70 70),Z2342,Z2342⟩,Z3215⟩,⟨⟨Z492,Z4776,Z492,Z492⟩,⟨Z1534,Z6016,Z1534,Z1534⟩,⟨(R u113 Z2529 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨(R u79 Z747 79),(R (R Z5017 u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1929 38),Z6244,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2699 u100 100),(R Z7444 u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3716⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z5234 u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6694 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2989,(R Z7734 u98 98),Z2989,Z2989⟩,Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21734 ok21734)
