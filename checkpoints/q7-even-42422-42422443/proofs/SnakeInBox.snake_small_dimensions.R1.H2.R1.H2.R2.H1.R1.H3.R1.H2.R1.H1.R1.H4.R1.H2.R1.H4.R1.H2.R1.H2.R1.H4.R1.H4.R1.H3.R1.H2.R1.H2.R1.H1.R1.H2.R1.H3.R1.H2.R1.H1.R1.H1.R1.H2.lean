import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 1062950677062189076) (lf 57349)) (node (lf 10847144907794593103878) (lf 131948911755288) (lf 118761216049220) (lf 10847144907794593103878)) (node (lf 16174948559) (lf 1080980466318344244) (lf 16174948559) (lf 16174948559)) (node (lf 132506990739664) (lf 1062958376529264710) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 9597722763) (lf 3416479) (lf 909820588183650346) (lf 9597722763)) (node (lf 62126769446957) (lf 105557411594268) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 9298239996915272777818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693423836756607080) (lf 747672308155727880) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 936836693155217544) (lf 107214597963828) (lf 945863679390810160) (lf 936836693155217544)) (node (lf 9224227824150620029082) (lf 1135043453861691420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 122605479002132) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 972886380290555912) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 1080943082922672144) (lf 1098986073566904388) (lf 12550627475)) (node (lf 47834057990151) (lf 954858784151732270) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 127550328660016) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 1044936278015803404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3490135) (lf 8117450179329202356244) (lf 1597587)) (node (lf 1908921) (lf 819750793317302296) (lf 9003002007648207601732) (lf 1908921)) (node (lf 133605092925651) (lf 8855364996966898057270) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 127557309030504) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 1044936280029069354) (lf 9887580933094851559428)) (node (lf 102266796662930) (lf 1080959575597105180) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798002144061571270) (lf 1004400582565707784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 101164196954120) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 954868679756480547) (lf 120960238452784) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 117653515960364) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 105014500917286) (lf 7852597349) (lf 7852597349)) (node (lf 1126035162746568894) (lf 1098997065461956616) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 85837127663781805736280084) (lf 864770297587728400) (lf 1062964973129269330) (lf 85837127663781805736280084)) (node (lf 12175256455500754599946) (lf 7822284274044454305838) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 107764958822468) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440941) (lf 8560172032700990390284) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3260771) (lf 990910675210174484) (lf 1220741)) (node (lf 33538393350187) (lf 138546787024920) (lf 127557846040680) (lf 33538393350187)) (node (lf 51132995624981) (lf 9150666026733141884986) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 13086588956) (lf 8560181056392919564330) (lf 9731956875)) (node (lf 11437512784544503578646) (lf 963870381587218460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696388745191309338) (lf 990896930509520904) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 8560090965708674318344) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 819734300642705424) (lf 1044936280565940274) (lf 116558232961156)) (node (lf 516151) (lf 954865381221548076) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1098983323579875366) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675))) (node (node (lf 1269911) (lf 7822257235954015617040) (lf 972885284268572732) (lf 1269911)) (node (lf 14832771269) (lf 8855419035764380090414) (lf 14832771269) (lf 14832771269)) (node (lf 16980484325) (lf 1004410481660166204) (lf 16980484325) (lf 16980484325)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1062950678270148646) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1080977167783411736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 8043735292514105196622) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 972854494452875272) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 105557411594275) (lf 115461069619248) (lf 10035172900632860393480)) (node (lf 1531963) (lf 1135012667535654940) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 882810539720867852) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 936852085713371144) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642887) (lf 927820693310242832) (lf 882808893406216252) (lf 14429642887)) (node (lf 581699) (lf 1080980466318344236) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 1098983323848310826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 945832893065068556) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 8855401004873196158992) (lf 990910677894529084) (lf 4362346521)) (node (lf 43435743043599) (lf 954865381221548084) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 118757188304916) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 7453331363877431509012) (lf 90119)) (node (lf 15503581351) (lf 3490021400) (lf 1098992671441977412) (lf 15503581351)) (node (lf 1728595) (lf 1080983764853276724) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476787339) (lf 3408255) (lf 1062942977795948586) (lf 11476787339)) (node (lf 11216124835161333678124) (lf 119852807585820) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 47834326425623) (lf 127558314950719) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 8560036922513145774088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570207763) (lf 116553870237748) (lf 1062957271447273520) (lf 5570207763)) (node (lf 35738222026805) (lf 864786790262095916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 1004406080929234964) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 8560199052099731406856) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 6715398548333900709904) (lf 1044943977549987910) (lf 14698373275)) (node (lf 1035945575865442498) (lf 1135002771930906670) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 134155384815664) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 7305757406889440149516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 8117459186528457113620) (lf 1409359877)) (node (lf 1400875) (lf 954858784151683096) (lf 118761216065606) (lf 1400875)) (node (lf 133604958691475) (lf 9298140897932261146678) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 122610043732050) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605188) (lf 1135014318145765392) (lf 7305757423382114566186) (lf 9887652997286160605188)) (node (lf 1089973376620322962) (lf 102258474123292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 1004406080123928584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 909801896485978120) (lf 8389615675) (lf 8389615675))) (node (node (lf 46730922074131) (lf 1080969471201927232) (lf 1044950569250865200) (lf 46730922074131)) (node (lf 68723570810925) (lf 138546787024940) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 860290894061338662) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 8707908112678497615880) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 981863889644191760) (lf 129756869099628) (lf 270363)) (node (lf 15772278987) (lf 9150449847353957941294) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930605) (lf 122609103994954) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 8560181039900245147660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 8560280123490093989908) (lf 2617319431)) (node (lf 59927477723179) (lf 864793387331960856) (lf 1062977069367787624) (lf 59927477723179)) (node (lf 64327672045637) (lf 9150512907644345892928) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 1099005865245966440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222795) (lf 13086654492) (lf 8707908131370195288106) (lf 11745222795)) (node (lf 135802102669491) (lf 1135007169977434140) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1062954524547579912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 882806691161735176) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14228299908) (lf 954842291477086224) (lf 972880885550907442) (lf 14228299908)) (node (lf 1564855) (lf 1135009369000722476) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 122607895920682) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 7231889365801174908940) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 9002893916859104002108) (lf 1237135)) (node (lf 14832771213) (lf 9298276001523035996206) (lf 14832771213) (lf 14832771213)) (node (lf 7584210991) (lf 1004423675799896124) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 765693303735009300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 9002857875967457067046) (lf 1677860873)) (node (lf 131403384971407) (lf 1117009263874179096) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007239381) (lf 9298239990318203011150) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880247) (lf 6272559592575707807752) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436856328) (lf 116561319460908) (lf 129754720993328) (lf 10035244966473436856328)) (node (lf 94905178124558541550665754) (lf 981901273039798300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 909832137485139980) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 8560136001704948105224) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143619751945) (lf 1080943082922541072) (lf 990895284463304764) (lf 18143619751945)) (node (lf 1630403) (lf 1117010363385823276) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 14966784048) (lf 8121032805) (lf 8121032805)) (node (lf 3277077) (lf 1062926485121531916) (lf 3277077) (lf 3277077))) (node (node (lf 532513) (lf 9298140877041540218896) (lf 8560280145480326545468) (lf 532513)) (node (lf 114912858300615) (lf 927847081589604404) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242088) (lf 1044957722250641476) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 1098959680723877908) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 8117414150532183326740) (lf 1106053)) (node (lf 1035927981531652230) (lf 113254932512792) (lf 8707809066472044118084) (lf 1035927981531652230)) (node (lf 63228026216531) (lf 1135039055815114804) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 1044957722653294666) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 107212047613968) (lf 7231925411090868355114) (lf 13624500363)) (node (lf 1466419) (lf 95661001654300) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 1004384089891045384) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 6936741458422261956616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 136347495333923) (lf 118760543928368) (lf 10403094675)) (node (lf 33539064504365) (lf 1080959575597105196) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 122609506353172) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 1044949471886901256) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 7822203192758487072784) (lf 1044946176573243466) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 1004410480989077554) (lf 15906726059) (lf 15906726059)) (node (lf 3260711) (lf 8560136003903971360780) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 990906277163663380) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1116988373152940056) (lf 1044953874094161990) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 7822284280641524072506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 1099000918718709842) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 107214061027352) (lf 8560136020396645777450) (lf 1171471)) (node (lf 64325524299797) (lf 119852807651356) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354006221012) (lf 1004411577682149384) (lf 136354006221012) (lf 136354006221012)) (node (lf 114248065300118170422165562) (lf 990866690986606600) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 29138736029701) (lf 1080981565829988387) (lf 129756868476976) (lf 29138736029701)) (node (lf 12886450362) (lf 954863182198259756) (lf 12886450362) (lf 12886450362)) (node (lf 1908965) (lf 122609506500646) (lf 1908965) (lf 1908965)) (node (lf 1056881) (lf 828743704692031500) (lf 1056881) (lf 1056881))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 1098999267706437724) (lf 221199)) (node (lf 14027415749) (lf 9298086850338686091310) (lf 14027415749) (lf 14027415749)) (node (lf 13429788191944845590572) (lf 14497079480) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211569) (lf 1044949472155336716) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9003074038853966594068) (lf 9597689991)) (node (lf 59926672416781) (lf 927847081589604376) (lf 9003002015344788996178) (lf 59926672416781)) (node (lf 12544308438262509879316) (lf 9298113881832055013440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980628) (lf 5460866824533992112136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892968591) (lf 119852807512092) (lf 945853783786012720) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1080966172666970140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1004384090159480844) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558109) (lf 118759604944904) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3691192343) (lf 1116971880478343184) (lf 7453367409167124955186) (lf 3691192343)) (node (lf 96718788228421268288176160) (lf 981890277923356716) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15638257831) (lf 891817740988891178) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 8560054939110678544396) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 8855301925681393827856) (lf 8560199080687033729084) (lf 1826959)) (node (lf 15906611341) (lf 954863182198259764) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 1062954528037240892) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 972870987932844052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 8560172046994641551398) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 1135026961187029016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 9150566961834990714964) (lf 134704738771093) (lf 134704738771093)) (node (lf 9150697582724241866934) (lf 7231790284410349322248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88520417976457) (lf 138546786959395) (lf 118759872757808) (lf 88520417976457)) (node (lf 103916399648923) (lf 981902372551442460) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1004423672578670604) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 936856483759947784) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1261021641035644936) (lf 79168327221264) (lf 891820490707484740) (lf 1261021641035644936)) (node (lf 11953940565910645915652) (lf 1135026961187029036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 122608700391472) (lf 16175145191) (lf 16175145191)) (node (lf 3408153) (lf 8707664920497642422284) (lf 3408153) (lf 3408153))) (node (node (lf 352291) (lf 2953019416) (lf 936857587298123844) (lf 352291)) (node (lf 114912858267791) (lf 1116998268757737524) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188991536) (lf 909835989198389318) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3293509) (lf 882806691967041556) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 7305793440084505690132) (lf 1138823)) (node (lf 12416508041) (lf 131948911886360) (lf 1062968272469459012) (lf 12416508041)) (node (lf 102158438002440724053245970) (lf 7896071254737473241142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 14497218751) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957888523) (lf 79168327147536) (lf 891813892698193962) (lf 24740957888523)) (node (lf 92487031319405306755432466) (lf 927837185984806940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415255) (lf 74771018940424) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933496) (lf 972870987127537672) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161207443) (lf 878304194132918326) (lf 118760812396592) (lf 14161207443)) (node (lf 68723570860061) (lf 102258474123308) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 9002956938666584981512) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 9150368766067990708240) (lf 127557308973160) (lf 51131384569877)) (node (lf 7046995977) (lf 8855274920576303972398) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 1044957721042681906) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 936856484028383244) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 972892978165727252) (lf 13221568645)) (node (lf 128655344124075) (lf 113254932578328) (lf 9003056051943247773766) (lf 128655344124075)) (node (lf 8929206034056095482002) (lf 9298023806540972556346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187076642734132) (lf 129757339123820) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301739535) (lf 116561319460888) (lf 972885283060613162) (lf 5301739535)) (node (lf 1387172460461703188) (lf 837769590141796380) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398278219) (lf 122609506254856) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 828760197098258440) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980732527781374738436) (lf 79166716444688) (lf 1062977062656868400) (lf 83418980732527781374738436)) (node (lf 16912982202) (lf 1116992771199516716) (lf 16912982202) (lf 16912982202)) (node (lf 16443547845) (lf 1044940128051331110) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 7748299120674179547148) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 7305793462074738245692) (lf 1319063)) (node (lf 15906463941) (lf 9150539919346505515054) (lf 15906463941) (lf 15906463941)) (node (lf 16980484331) (lf 129755191378028) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 1062968268711362572) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 1098969576328527910) (lf 13355835527)) (node (lf 1433647) (lf 1080969471201902616) (lf 1099008065946943596) (lf 1433647)) (node (lf 134704738771155) (lf 9298140903429819285568) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147447) (lf 6936606350433440595976) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 3490021411) (lf 107764488110128) (lf 26939175854089)) (node (lf 136902151184567) (lf 954868679756480540) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 105015709630476) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 1098979473275912200) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 79168327090192) (lf 8560181060790966075442) (lf 5838921751)) (node (lf 106115624304824) (lf 1080977167783411756) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 122610043404330) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 846753699786522636) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 8043735258429244735504) (lf 1062963873886076988) (lf 2214830097)) (node (lf 1062970471896088716) (lf 1116992771199516724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 882786895388868628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 8707908129171172032550) (lf 2885787659)) (node (lf 35737416622097) (lf 95660598984732) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 9298140915524447191126) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515496) (lf 8117233999950018412552) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 878307492130979886) (lf 1098981670956531760) (lf 720655664502898824)) (node (lf 138001394393243) (lf 1117012562409111580) (lf 138001394393243) (lf 138001394393243)) (node (lf 193522637176864) (lf 1099000914021089292) (lf 193522637176864) (lf 193522637176864)) (node (lf 1139548161054703804) (lf 8560172030501967134728) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946378259) (lf 927820693310373904) (lf 118760410644548) (lf 1946378259)) (node (lf 5839118407) (lf 819750793317351470) (lf 5839118407) (lf 5839118407)) (node (lf 16712016101) (lf 14966980656) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 909828289194442764) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 105557411463192) (lf 8707755023276515573828) (lf 1368103)) (node (lf 8191291231262545068174) (lf 1080977167783411764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 122610043633734) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457353) (lf 945857086750343188) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 1098979474081218580) (lf 90117)) (node (lf 10847144912192639614982) (lf 136347495137304) (lf 990906280384888900) (lf 10847144912192639614982)) (node (lf 14027448465) (lf 1117009263874179124) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 1062972120894373958) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 3539325) (lf 118758664699946) (lf 10403029131)) (node (lf 62125695672337) (lf 113254932512796) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 9298276025712291807322) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775554793) (lf 6936723444023752441864) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 113254932578339) (lf 118760409694256) (lf 1204243)) (node (lf 9224227824150619963546) (lf 95661001654316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1004400583371014164) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 8707754990291166740488) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 1116971880478507024) (lf 114362498351174) (lf 14698111123)) (node (lf 56630687883271) (lf 963865983540690990) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 127556167467056) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 1062950676525318156) (lf 3359007) (lf 3359007)))) (node (node (node (lf 873778601320824964) (lf 3359067) (lf 8560172037099036901396) (lf 873778601320824964)) (node (lf 1908873) (lf 837765192095219736) (lf 8707908145663846449220) (lf 1908873)) (node (lf 118211795902611) (lf 8855392018564662329398) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306159669) (lf 127558315802728) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887652990688889487364) (lf 981891930814890000) (lf 1062950678538584106) (lf 9887652990688889487364)) (node (lf 133053390700723) (lf 1116988373152940060) (lf 133053390700723) (lf 133053390700723)) (node (lf 8191327264458147414166) (lf 105015709597704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 846751500763267080) (lf 8389615731) (lf 8389615731))) (node (node (lf 1220629) (lf 954868679756505152) (lf 127557308317744) (lf 1220629)) (node (lf 68723839311917) (lf 119852807651372) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 860285396503117862) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 8560280116893024223240) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 927820693310439440) (lf 1098993770148298834) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 7896071250339426730030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722712109) (lf 122608701341764) (lf 62129722712109) (lf 62129722712109)) (node (lf 3506477) (lf 8707745985290935238668) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 1044953870738718740) (lf 13221666949)) (node (lf 26941055131661) (lf 864791188308672536) (lf 129756869296236) (lf 26941055131661)) (node (lf 64327135158341) (lf 9298239979323086733370) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 1099000919389798492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956871) (lf 107214061027356) (lf 8560199070791429079082) (lf 9731956871)) (node (lf 11437512784544503480342) (lf 981884780365135900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855819) (lf 1004423672310235144) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 8707664918298619166728) (lf 16846119099) (lf 16846119099))) (node (node (lf 14228299922) (lf 837748699420622864) (lf 1062950679075455026) (lf 14228299922)) (node (lf 516143) (lf 981886979388424236) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 765688905688498188) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 8855274904083629555728) (lf 8117450201319434911804) (lf 1269903)) (node (lf 15906513093) (lf 9298140893534214635566) (lf 15906513093) (lf 15906513093)) (node (lf 1135039063399416036) (lf 1004413780195098684) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424565) (lf 6936723450620822208532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1140924423) (lf 3178869) (lf 7231970444888118886438) (lf 1140924423)) (node (lf 91277957943849737030778894) (lf 963886874261880856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 117112149942421) (lf 9298113889528636407886) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 8117197971152999383048) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035244958226898321416) (lf 105557613084716) (lf 14497022000) (lf 10035244958226898321416)) (node (lf 33539064487979) (lf 954876376337989660) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492372788973043740) (lf 1004410478438940684) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 7748479262460251439112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 954842291477118992) (lf 891816092660973628) (lf 14429905047)) (node (lf 614467) (lf 1117009263874179116) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 1099000916034355242) (lf 7584161895) (lf 7584161895)) (node (lf 3490065) (lf 118756651433996) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 9150548910053085855760) (lf 1044953873423073340) (lf 270361)) (node (lf 1504262753983479878) (lf 1080966172666970164) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 62129722695729) (lf 122610043617348) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506497) (lf 990873288056373268) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 936852086518677524) (lf 155659)) (node (lf 12282290311) (lf 100059182366744) (lf 972892981386952772) (lf 12282290311)) (node (lf 50033618231379) (lf 1117012562409111604) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 122610043666506) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 3441023) (lf 1098971775351783466) (lf 13624270987)) (node (lf 11216124826914795126800) (lf 131948911886364) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1540295949585891350) (lf 860264503768612872) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 136905775456441) (lf 8707610875103090622472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422773267) (lf 131948911951907) (lf 1098986069003108400) (lf 3422773267)) (node (lf 35738222026797) (lf 927837185984806956) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1004410478975811604) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 8707773004689676255240) (lf 974959) (lf 974959))) (node (node (lf 981886983751221386) (lf 6862972500923845558288) (lf 1062958376059502662) (lf 981886983751221386)) (node (lf 963883583311200390) (lf 6863008546213539004462) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 105015709941810) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 7453331359479384997900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 8560181044298291658772) (lf 4630585349)) (node (lf 32438747504683) (lf 963865983540641816) (lf 990906280519106630) (lf 32438747504683)) (node (lf 133605361377491) (lf 9150666024534118629430) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 1004423677276291154) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940491) (lf 2953076760) (lf 936852087995072554) (lf 9731940491)) (node (lf 33538661834773) (lf 105557411659804) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043093) (lf 882810539452432392) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255332411) (lf 114358336487432) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465171) (lf 1080971125838446656) (lf 1098993765584617520) (lf 29139004465171)) (node (lf 68723570810909) (lf 837769590141796396) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906709733) (lf 1004410480183771174) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 9003056017858387312648) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 1080943082922737680) (lf 134154915610740) (lf 270359)) (node (lf 15772377291) (lf 9298023799943902789678) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 13960208568) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 8707754992490189996044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3195245) (lf 9003001981259928535060) (lf 4764803079)) (node (lf 59926403964941) (lf 927843783054671896) (lf 1099005866386817128) (lf 59926403964941)) (node (lf 51132995510293) (lf 8043735284817523802176) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 1099005867393450088) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 107214597963804) (lf 101167015542832) (lf 13892706443)) (node (lf 100617327796375) (lf 864793387331960860) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1062972116733624328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084829) (lf 891813890416492552) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237015) (lf 963849490866044944) (lf 8117414167024857743410) (lf 1237015)) (node (lf 1564847) (lf 927847081589604396) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 860290894329774122) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 7822284257551779889168) (lf 972886383780216892) (lf 1564823)) (node (lf 15906513037) (lf 837769590141796404) (lf 15906513037) (lf 15906513037)) (node (lf 7449731119) (lf 1044938474622804028) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 828755799856988180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 7305793449980110340134) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 1135023662652096536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 8043744303011894837332) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 666607514862911496) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 117660831105068) (lf 134152767569968) (lf 79724190736521)) (node (lf 94905178124558541550600218) (lf 1080980466318344220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353237) (lf 1004413776973873164) (lf 16980353237) (lf 16980353237)) (node (lf 139105067180221) (lf 8707709954294892953608) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330320810210796666888) (lf 1116971880478375952) (lf 1044938479991849020) (lf 10330320810210796666888)) (node (lf 1663171) (lf 1135024762163740716) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 105015977410608) (lf 8121098345) (lf 8121098345)) (node (lf 3293461) (lf 1098955282677366796) (lf 3293461) (lf 3293461))) (node (node (lf 12953329809) (lf 9150666003643397701648) (lf 9003002003250161090620) (lf 12953329809)) (node (lf 131405666967755) (lf 954868679756480564) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510992432) (lf 1062957277017636932) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3195205) (lf 828760197903564820) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 8560136008302017871892) (lf 1138821)) (node (lf 1515687) (lf 116553870049304) (lf 9002956971651933814852) (lf 1515687)) (node (lf 50033618214931) (lf 1135043453861691444) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 1062972121162809418) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 79167790276624) (lf 8560090984400371990570) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 819750793317302300) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 1004393985495842824) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 7231889363602151653384) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 136347495456820) (lf 990900775847247920) (lf 12013707411)) (node (lf 33539064504349) (lf 1116988373152940076) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 1062963870396416008) (lf 2056415) (lf 2056415))) (node (node (lf 51129505521677) (lf 7895990169053459496976) (lf 1062960575082758218) (lf 51129505521677)) (node (lf 7047012421) (lf 9150404811357684154414) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 122610043469874) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 8707709956493916209164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 1044949472692207636) (lf 9463472261)) (node (lf 102816082649227) (lf 1135002771930857496) (lf 1062968272603676742) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 8043645209526441345082) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582258228) (lf 122610312216668) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1140973579) (lf 107215269134360) (lf 9002857878166480322602) (lf 1140973579)) (node (lf 1387141674136125460) (lf 131948911951900) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 16644776150) (lf 909832137216704520) (lf 16644776150) (lf 16644776150)) (node (lf 16980599027) (lf 1044909887320358920) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 1117012562409111587) (lf 134154915053616) (lf 46732801155093)) (node (lf 138551351550138) (lf 963870381587218476) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443613413) (lf 1004418176765280294) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 6936642381429482881036) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 7600878292670588829712) (lf 1062977067757174888) (lf 188431)) (node (lf 14832771275) (lf 7896161322331974303790) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314358828) (lf 14967046328) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244337) (lf 1062963870664851468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 101166210220070) (lf 10134560903)) (node (lf 59927477723149) (lf 954868679756480536) (lf 9003056058540317540434) (lf 59927477723149)) (node (lf 12544308438262509764628) (lf 8855401031261475225664) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982748884) (lf 6272523563778688778248) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7600842263877932630150) (lf 131954482479132) (lf 118759201587248) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 1116994970222805020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 990893082218823688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 1134986279256260624) (lf 8560172053591711318066) (lf 5838675991)) (node (lf 11806492703664705503264) (lf 1080969471201902636) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040911047) (lf 1004411579963850794) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 8707628891700623392780) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 9150449830861283524624) (lf 118761215983676) (lf 8191210140627507527822)) (node (lf 1062970472298791108) (lf 963870381587218484) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194287) (lf 1062972120223285308) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 8560054943508725055508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3473785) (lf 8707745999584586399782) (lf 1138699)) (node (lf 35737416622125) (lf 1117024657037197336) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 9298140914424935563348) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7305577260705321746440) (lf 2039929) (lf 2039929))) (node (node (lf 114908697043081) (lf 138546787147820) (lf 990895278289027120) (lf 114908697043081)) (node (lf 138001394393267) (lf 1080981565829988380) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1044940126306500620) (lf 1827023) (lf 1827023)) (node (lf 139104664395965) (lf 7748515291257270468616) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1261025489527685128) (lf 819734300642869264) (lf 909834889216999492) (lf 1261025489527685128)) (node (lf 15369674949) (lf 1117024657037197356) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 108864469516336) (lf 16712016103) (lf 16712016103)) (node (lf 3424537) (lf 846777894411141132) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 95660598853656) (lf 972886384317087812) (lf 417827)) (node (lf 131405666967695) (lf 1135012667535654964) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 114362498408518) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342661) (lf 891813891221798932) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 936856484565254164) (lf 1204359)) (node (lf 15637880999) (lf 136347495268376) (lf 1098997069488488516) (lf 15637880999)) (node (lf 102158438020455122562727954) (lf 8855301946572114755638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 14967046352) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 79169333919760) (lf 909828291207708714) (lf 15944059559941)) (node (lf 102816619585683) (lf 954858784151683100) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 105012487651336) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521802424) (lf 8560054936911655288840) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 1044946171204288560) (lf 12013756563)) (node (lf 35738221977645) (lf 105557411659820) (lf 35738221977645) (lf 35738221977645)) (node (lf 1089999768121016514) (lf 1044957719029415956) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023615) (lf 990910674404868104) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 9297942718657935556624) (lf 129756332228716) (lf 51131384569869)) (node (lf 180326886850568) (lf 9150422825756193669166) (lf 180326886850568) (lf 180326886850568)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 7748515293456293724172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 8117513229723985657876) (lf 10000375941)) (node (lf 128654538793098) (lf 116553870114840) (lf 8560235117180634153034) (lf 128654538793098)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 134155385634932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723147) (lf 131948911812632) (lf 8560172049193664806954) (lf 5301723147)) (node (lf 1387172460931489812) (lf 864791188308672540) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 50033349713947) (lf 1004418174752014344) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 6936777487219280986120) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840614172431630340) (lf 79167790186512) (lf 1099005860212703280) (lf 83418980840614172431630340)) (node (lf 16913006781) (lf 1135007169977434156) (lf 16913006781) (lf 16913006781)) (node (lf 2007269) (lf 1044957720237375526) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 972858892767887372) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 7453367414664683094076) (lf 1319055)) (node (lf 15906611403) (lf 9298113871936450363438) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 129757338861676) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 8560280119092047478796) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 828760199111524390) (lf 13355901063)) (node (lf 26941189349415) (lf 1116998268757737496) (lf 9003056064037875679324) (lf 26941189349415)) (node (lf 119311307530389) (lf 9150666030031676768320) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896951) (lf 7231754255613330292744) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 4496719916) (lf 108863999754288) (lf 26939175837705)) (node (lf 16711622839) (lf 981890277923356700) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 122607895674892) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 7231970428395444469768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 819734300642738192) (lf 1044953872751984690) (lf 12282159251)) (node (lf 106115624304800) (lf 1117005965339246636) (lf 106115624304800) (lf 106115624304800)) (node (lf 15503777959) (lf 990896932791222314) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 882782497342357516) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 8855391997673941401616) (lf 1098992670905106492) (lf 4362346525)) (node (lf 1062970472298741900) (lf 1135007169977434164) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 891794094777827348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3219847) (lf 101166478655530) (lf 5033271307)) (node (lf 62126769446959) (lf 3490021404) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 9150666042126304673878) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693423836756623476) (lf 8559955857719852957704) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 936828446616682632) (lf 981891932828155950) (lf 891820483057057840) (lf 936828446616682632)) (node (lf 102816351084699) (lf 1135026961187029020) (lf 102816351084699) (lf 102816351084699)) (node (lf 193522637176864) (lf 860278798225293332) (lf 193522637176864) (lf 193522637176864)) (node (lf 1139548161054572732) (lf 8707745983091911983112) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 954842291477250064) (lf 990899682509815876) (lf 3959660571)) (node (lf 6912860231) (lf 837765192095268910) (lf 6912860231) (lf 6912860231)) (node (lf 16712081641) (lf 122609640030256) (lf 16712081641) (lf 16712081641)) (node (lf 3391773) (lf 114361558466572) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 113254932381720) (lf 9002902928456405270596) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 1117005965339246644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124990184) (lf 1004423676470984774) (lf 132507124990184) (lf 132507124990184)) (node (lf 3162443) (lf 118759605043220) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 7231970434992514236436) (lf 286725)) (node (lf 12282355879) (lf 138546786828312) (lf 1044949475913433156) (lf 12282355879)) (node (lf 16174948497) (lf 1135023662652096564) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3359103) (lf 990885382684278826) (lf 11476770955)) (node (lf 62126769446929) (lf 116553870049308) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 7231871349203642138632) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1812111379) (lf 113262784528436) (lf 990899676335603760) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 819750793317302316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 105015709696020) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 9002902895471056437256) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1134986279256424464) (lf 118760544862278) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 1080959575597154350) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 127558314950704) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 1098979473544347660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3391835) (lf 8707745989688981749780) (lf 1089541)) (node (lf 15637880969) (lf 864786790262095896) (lf 9003056050843736145988) (lf 15637880969)) (node (lf 133605361361107) (lf 8855401025763917086774) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415221) (lf 129757339058284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887652997286160605194) (lf 1080971122617221136) (lf 1098979475557613610) (lf 9887652997286160605194)) (node (lf 133053122240658) (lf 1135002771930857500) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798002144061571222) (lf 122607895642120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615723) (lf 882780298319101960) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944596496403) (lf 963877535526600768) (lf 134154378182704) (lf 15944596496403)) (node (lf 68723839311901) (lf 131948911951916) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 105015709843494) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 8707854069482969071624) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 954842291477315600) (lf 120960776077404) (lf 85837127663780156267462668)) (node (lf 12175328519691862294538) (lf 8043645202929371578414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 108864470450246) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 9002893890470824935436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1613957) (lf 3342691) (lf 1062968269248233492) (lf 1613957)) (node (lf 59926672416811) (lf 954863182198259736) (lf 1044956073788506204) (lf 59926672416811)) (node (lf 46734814781461) (lf 7822347334334842257472) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 1062977068226936936) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745239183) (lf 3489947676) (lf 1044949474168602666) (lf 11745239183)) (node (lf 101717107957927) (lf 1080963973643681820) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1044940126038065160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 116558232961156) (lf 864770297587499024) (lf 1098979476094484530) (lf 116558232961156)) (node (lf 1581247) (lf 1080966172666970156) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 105014769352746) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 828755799320117260) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 9150422809263519252496) (lf 8560172059089269456956) (lf 1564827)) (node (lf 14027366541) (lf 9150666020136072118318) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 1004418178241675324) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795335) (lf 3277173) (lf 8117414160427787976742) (lf 1677795335)) (node (lf 96218744414351) (lf 981901273039798296) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 9298140911126400680014) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 8559919828922833928200) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244966473436872716) (lf 107215269134380) (lf 120958627840048) (lf 10035244966473436872716)) (node (lf 67624059232307) (lf 981897974504865820) (lf 67624059232307) (lf 67624059232307)) (node (lf 14832853205) (lf 891817738975625228) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 972880882732335112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 963849490866077712) (lf 114361827262524) (lf 963870385950048390)) (node (lf 680003) (lf 1135023662652096556) (lf 680003) (lf 680003)) (node (lf 8121032807) (lf 105015306240048) (lf 8121032807) (lf 8121032807)) (node (lf 3522833) (lf 990868890009862156) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 8855419019271705673744) (lf 1062968271932588092) (lf 4362346513)) (node (lf 1504262753983479822) (lf 1116994970222805044) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 70926084186161) (lf 1004423676336767044) (lf 70926084186161) (lf 70926084186161)) (node (lf 3522881) (lf 1044916484390125588) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3539279) (lf 7748479269057321205780) (lf 286739)) (node (lf 15503646887) (lf 102258474057752) (lf 8117513256112264724548) (lf 15503646887)) (node (lf 63228026200147) (lf 1135026961187029044) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 3506559) (lf 828760199379959850) (lf 11476885643)) (node (lf 11216124835161333678096) (lf 136347495268380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1540295949585793046) (lf 1004379691844468744) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 136905775325369) (lf 765686706665242632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 131948912074804) (lf 114362497417264) (lf 5570453523)) (node (lf 35738222026781) (lf 954858784151683116) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1004411578487455764) (lf 1990885) (lf 1990885)) (node (lf 14093889000144529899582) (lf 118761215557640) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 15944730714125) (lf 7084333429808762830864) (lf 1098987173078532166) (lf 15944730714125)) (node (lf 1035941177349128326) (lf 7084369475098456277038) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 122607895986226) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 936852085981806604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 9002920916466635718676) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 981880382318559256) (lf 1044949476047650886) (lf 90067113590792198824411146)) (node (lf 120410953375891) (lf 9298239977124063477814) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 1044957723190165586) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940485) (lf 4496654360) (lf 972880885014036522) (lf 9731940485)) (node (lf 64325524299827) (lf 113254932578332) (lf 64325524299827) (lf 64325524299827)) (node (lf 136354006221012) (lf 1004410478170505224) (lf 136354006221012) (lf 136354006221012)) (node (lf 8255266875) (lf 945830694041813000) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004497941) (lf 1116999922857476160) (lf 120960775323696) (lf 29139004497941)) (node (lf 68723570745373) (lf 864791188308672556) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1004411579695415334) (lf 16443580645) (lf 16443580645)) (node (lf 1056889) (lf 9003074032256896827400) (lf 1056889) (lf 1056889))) (node (node (lf 270351) (lf 1116971880478572560) (lf 1044956072177893468) (lf 270351)) (node (lf 14698504331) (lf 7822347324439237607470) (lf 14698504331) (lf 14698504331)) (node (lf 13429734148749317144620) (lf 14966980792) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 118761215590412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 8707908119275567382548) (lf 2617368583)) (node (lf 33538393350157) (lf 954865381221548056) (lf 990910679370924114) (lf 33538393350157)) (node (lf 64327672045589) (lf 8855392024062220468288) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 1099008064269221996) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222791) (lf 116553869975580) (lf 846774590507466800) (lf 11745222791)) (node (lf 135801968418983) (lf 927843783054671900) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1098983321566609416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 909828288926007304) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910035) (lf 981863889643962384) (lf 8560136024794692288562) (lf 1677910035)) (node (lf 1581121) (lf 954868679756480556) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 936842190377009164) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 8560181066288524214332) (lf 1826967)) (node (lf 15906611397) (lf 864791188308672564) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 1044940129527726140) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 6936741465019331723284) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9731907719) (lf 3408249) (lf 936856485773213734) (lf 9731907719)) (node (lf 1071961176664260774) (lf 1080981565829988376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 8855401042256591503444) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059469) (lf 131954482479148) (lf 882808885621522480) (lf 114908697059469)) (node (lf 94905178124557991190806554) (lf 1117009263874179100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944788) (lf 122609506287628) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067049149) (lf 9002857859474782650376) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330320810210796666888) (lf 1134986279256293392) (lf 1062952878501363772) (lf 10330320810210796666888)) (node (lf 1728707) (lf 1080983764853276716) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 122608163455024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326229) (lf 828760197366693900) (lf 3326229) (lf 3326229))) (node (node (lf 12886220944) (lf 9298239956233342550032) (lf 8707908141265799938108) (lf 12886220944)) (node (lf 114912858300559) (lf 981890277923356724) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323242032) (lf 1062972120760156228) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3227973) (lf 972875385979420692) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 8707709960891962720276) (lf 1204357)) (node (lf 1368201) (lf 117653515894808) (lf 990910678431400004) (lf 1368201)) (node (lf 102158438020456222141603906) (lf 7822257256844736544822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 79169333854224) (lf 846777896424407082) (lf 1155085)) (node (lf 63225878470707) (lf 837765192095219740) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 860280996443275272) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 7305676339897124077576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 136352529055796) (lf 1044943972181000240) (lf 14161191059)) (node (lf 68723570860085) (lf 1135002771930857516) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 122610043224084) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 1098992667415445512) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 8043564121643404345360) (lf 115462681067602) (lf 33537050976269)) (node (lf 4765294601) (lf 9297978763947629002798) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 1004423675128807474) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 9002857861673805905932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1062963871201722388) (lf 10000343173)) (node (lf 129205167055019) (lf 102258474123288) (lf 8560280150977884684358) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 8855301948771138011194) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 127557845901416) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973575) (lf 113254932439064) (lf 7305793452179133595690) (lf 1140973575)) (node (lf 1387172460931489842) (lf 136347495333916) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16644776148) (lf 1004413776705437704) (lf 16644776148) (lf 16644776148)) (node (lf 16980599019) (lf 1062924286098276360) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465157) (lf 1135026965952036954) (lf 1044956066809086000) (lf 29139004465157)) (node (lf 138551351550138) (lf 981884780365135916) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906676933) (lf 122610043371558) (lf 15906676933) (lf 15906676933)) (node (lf 1056833) (lf 7231790286609372577804) (lf 1056833) (lf 1056833))) (node (node (lf 10551816850932691550222) (lf 7822239221555506102288) (lf 1099005864776204392) (lf 10551816850932691550222)) (node (lf 15906513099) (lf 8043735274921919152174) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091627) (lf 122610311954524) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326257) (lf 9002956940865608237068) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 882796790993518630) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 963875879145439256) (lf 1098999269853921372) (lf 90673421238059478307651596)) (node (lf 121510599237843) (lf 9150548936441364922432) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 630578717843881992) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 136352529055772) (lf 1044932977064558640) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1135009369000722460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1004393985764278284) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 1044936277747367944) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175955) (lf 79167790219280) (lf 8707746006181656166450) (lf 3691175955)) (node (lf 106115557171361) (lf 1116998268757737516) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 1004413778987139114) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 801717702841729036) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 9298023783451228373008) (lf 990906279848017980) (lf 1318945)) (node (lf 990906280788394124) (lf 981884780365135924) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943823) (lf 1099000917242314812) (lf 16040943823) (lf 16040943823)) (node (lf 3473723) (lf 101165002260500) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006739467) (lf 3506553) (lf 9002893904764476096550) (lf 1006739467)) (node (lf 26941189365777) (lf 1135039055815114776) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 9150666041026793046100) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393833) (lf 7748299118475156291592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114909770817677) (lf 138551552344108) (lf 1044938474622779440) (lf 114909770817677)) (node (lf 103916399583387) (lf 1117010363385823260) (lf 103916399583387) (lf 103916399583387)) (node (lf 23623368796) (lf 1044957718492545036) (lf 23623368796) (lf 23623368796)) (node (lf 139104127525053) (lf 972885280778911752) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1261025489527668744) (lf 837748699420786704) (lf 114362364133444) (lf 1261025489527668744)) (node (lf 1026937276495052932) (lf 1135039055815114796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 111063492804656) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473689) (lf 882806691430170636) (lf 3473689) (lf 3473689))) (node (node (lf 1876101) (lf 3489890328) (lf 8117459212916736180292) (lf 1876101)) (node (lf 131405532717255) (lf 954876376337989684) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 122609506762822) (lf 132507192107217) (lf 132507192107217)) (node (lf 3162439) (lf 909828289731313684) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 7748515297854340235284) (lf 1204363)) (node (lf 15637733513) (lf 138546786959384) (lf 8560280149878373056580) (lf 15637733513)) (node (lf 102158438020456222074355730) (lf 9150449851752004452406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 120960239263836) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 107212047810576) (lf 118759605223466) (lf 24740957921293)) (node (lf 133603213631667) (lf 963865983540641820) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 122604673695752) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531562716496056) (lf 8707628889501600137224) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 981891933365026870) (lf 1098989367538040880) (lf 14161240211)) (node (lf 35738221977629) (lf 113254932578348) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 1062972117538930708) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 1044953869933412360) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 819734300642934800) (lf 134154378739828) (lf 85835946946058649289785356)) (node (lf 180326886834184) (lf 9297996778346138517550) (lf 180326886834184) (lf 180326886834184)) (node (lf 9224444023324234301610) (lf 105015978426428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 972885281047347212) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155205) (lf 3162467) (lf 8560235087493820203028) (lf 1155205)) (node (lf 128655344099466) (lf 131948911951896) (lf 8560280153176907939914) (lf 128655344099466)) (node (lf 51132995625029) (lf 8855392020763685584954) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641320661) (lf 1044956072647655516) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301723143) (lf 131948912074776) (lf 8707746001783609655338) (lf 5301723143)) (node (lf 1499191) (lf 927841584031383580) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 118760074706952) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315707) (lf 7231925392399170682888) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 783705503086870544) (lf 1099008059235991600) (lf 83418980840616371454885892)) (node (lf 532543) (lf 864793387331960876) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 1062954526560845862) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 9297978747454954586128) (lf 936856487249608764) (lf 1564833)) (node (lf 14832722061) (lf 8855401021365870575662) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 134155385372788) (lf 16175177957) (lf 16175177957)) (node (lf 3326259) (lf 8707908114877520871436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 882806693175001126) (lf 13356032135)) (node (lf 26941189316623) (lf 1135012667535654936) (lf 9003074085033454960744) (lf 26941189316623)) (node (lf 134705007206611) (lf 9298239982621621616704) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 7305541231908302716936) (lf 7986667575) (lf 7986667575))) (node (node (lf 26940249612297) (lf 13086654508) (lf 111063023042608) (lf 26940249612297)) (node (lf 16711688377) (lf 1080969471201902620) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 860290892316508172) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 7305757404690416893960) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 837748699420655632) (lf 8707908135768241799218) (lf 14429642899)) (node (lf 106115624272032) (lf 1135020364117164076) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870068535266164902) (lf 1044940128319766570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408145) (lf 891789696731316236) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 9150539902853831098384) (lf 8560235109484052758588) (lf 270365)) (node (lf 1695823) (lf 864793387331960884) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 114359141793812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885804043) (lf 3244411) (lf 846770192460939306) (lf 2885804043)) (node (lf 62125695688721) (lf 100059182366748) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117540287063797563540) (lf 9298239994716249522262) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693419988264583272) (lf 8707529810309797806088) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 936836693155233932) (lf 1116999921649516590) (lf 909834881834975280) (lf 936836693155233932)) (node (lf 138001260109995) (lf 1117024657037197340) (lf 138001260109995) (lf 138001260109995)) (node (lf 23623368736) (lf 860280997248581652) (lf 23623368736) (lf 23623368736)) (node (lf 1139548160517701820) (lf 9002893888271801679880) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6107144219) (lf 963849490866208784) (lf 1044942878038360132) (lf 6107144219)) (node (lf 5302181895) (lf 864786790262145070) (lf 5302181895) (lf 5302181895)) (node (lf 1117024664621465828) (lf 14967046192) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 118759604977676) (lf 3440925) (lf 3440925))) (node (node (lf 56628540137479) (lf 116553869918232) (lf 8560199085085080240196) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 1135020364117164084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507124990160) (lf 1044943978019749958) (lf 132507124990160) (lf 132507124990160)) (node (lf 3244363) (lf 990893083024130068) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 7305757411287486660628) (lf 548869)) (node (lf 11745419399) (lf 95660598984728) (lf 1062963874422947908) (lf 11745419399)) (node (lf 131955422773392) (lf 1117010363385823284) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 122609506795594) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3383707) (lf 1044928579018031146) (lf 13624254603)) (node (lf 11215908654132681342992) (lf 117653515894812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426781003847) (lf 14967046207) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 972868788104249352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 116553870114851) (lf 1044942872669356080) (lf 3422724115)) (node (lf 1548349) (lf 837765192095219756) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 122607895740436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 972888579313844232) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 783705503489703952) (lf 990900782021443654) (lf 14698111115)) (node (lf 127008023109831) (lf 1116988373152989230) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 134153237332016) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 7231970430594467725324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3440987) (lf 9002893894868871446548) (lf 872488965)) (node (lf 127555698213000) (lf 927837185984806936) (lf 9003074065242245660740) (lf 127555698213000)) (node (lf 120410819158163) (lf 8855419040162426601526) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867109) (lf 134155385569396) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997285959254020) (lf 1116999919636250640) (lf 7231970447087142141994) (lf 9887652997285959254020)) (node (lf 133053390676114) (lf 100059182432284) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798002144061472918) (lf 860290892048072712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 891787497708060680) (lf 8389615707) (lf 8389615707))) (node (node (lf 29138736029715) (lf 1080969471201902627) (lf 990907372917112880) (lf 29138736029715)) (node (lf 33538661785629) (lf 136347495333932) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693637) (lf 122607895887910) (lf 7315693637) (lf 7315693637)) (node (lf 1056893) (lf 9003001974662858768392) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 963849490866274320) (lf 127557845844072) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 8855301942174068244526) (lf 14698537163) (lf 14698537163)) (node (lf 62129722662957) (lf 122608835559494) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408175) (lf 972886380558991372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1098997066267262996) (lf 1105927)) (node (lf 33538124898317) (lf 1080963973643681816) (lf 1062970472298020956) (lf 33538124898317)) (node (lf 64327135158293) (lf 8855365002464456196160) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 1062977070374420584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892722831) (lf 4496719900) (lf 1044953872215113770) (lf 13892722831)) (node (lf 101717107957911) (lf 1116992771199516700) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1044957718224109576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 846777894142705672) (lf 2072701) (lf 2072701))) (node (node (lf 116558232961156) (lf 927820693310210064) (lf 7231970451485188653106) (lf 116558232961156)) (node (lf 1564859) (lf 1116994970222805036) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 105015709876266) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 6936741460621285212172) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 9297996761853464100880) (lf 8707746011679214305340) (lf 1826971)) (node (lf 15906611409) (lf 9298239972726016966702) (lf 15906611409) (lf 15906611409)) (node (lf 7584211023) (lf 122610043551804) (lf 7584211023) (lf 7584211023)) (node (lf 3408183) (lf 8707610881700160389140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1677795333) (lf 3309941) (lf 8560136018197622521894) (lf 1677795333)) (node (lf 131403384971431) (lf 1080980466318344216) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237829) (lf 9150666037728258162766) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880279) (lf 8707493781512778776584) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872712) (lf 113262784528428) (lf 127555697705008) (lf 10035244966473436872712)) (node (lf 94902964506261946789871642) (lf 1117005965339246620) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 1004411577950584844) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245757) (lf 8117414143935113560072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 981863889643995152) (lf 118759873773628) (lf 13745439023113)) (node (lf 1614019) (lf 1080981565829988396) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 12819300400) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1044912086343614476) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 9150566924451595370512) (lf 1098997068951617596) (lf 270353)) (node (lf 1504262753983447054) (lf 1135009369000722484) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 70926084153393) (lf 1044942878508122180) (lf 70926084153393) (lf 70926084153393)) (node (lf 3547567) (lf 1062930883168043028) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 972880883537641492) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 105557411594264) (lf 8560235113882099269700) (lf 100617059360903)) (node (lf 50033483997203) (lf 1117024657037197364) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846332147) (lf 1044946177043005514) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 107212047581200) (lf 6936777505910978658346) (lf 13624369291)) (node (lf 11216124835161333661712) (lf 138546786959388) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441748167) (lf 860268901815189512) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 828755799051681800) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 131954482479156) (lf 945864778902454320) (lf 10134659219)) (node (lf 68723839311931) (lf 963865983540641836) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1004413777510744084) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 990906276358357000) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 7600842263873569800208) (lf 118760813297738) (lf 51129237069837)) (node (lf 1035945575395639430) (lf 7822239238048180518958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 882810542271004722) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 972880883000770572) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 118761215655956) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1080959575597105176) (lf 990910678565617734) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 7600923351756606799930) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 1062972121699680338) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79174300680324) (lf 13086588952) (lf 8117414162626811232298) (lf 79174300680324)) (node (lf 64324987412501) (lf 116553870114844) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564376788) (lf 891817738707189768) (lf 14564376788) (lf 14564376788)) (node (lf 8255135803) (lf 118756382998536) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1080980466318344227) (lf 127557845188656) (lf 46731190542357)) (node (lf 139101174472891) (lf 927841584031383596) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 1004413778718703654) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 666609713886167052) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 1134986279256490000) (lf 1062970470687408220) (lf 221207)) (node (lf 8634058124478159274122) (lf 9150512897748741242926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 122609640865874) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178801) (lf 990906276626792460) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 9003056024455457079316) (lf 4765048839)) (node (lf 59927477755949) (lf 1080966172666970136) (lf 1098997070428012626) (lf 59927477755949)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 1099008066416705644) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706439) (lf 116553870237724) (lf 882803388063301680) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 954865381221548060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 114361558433800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 1080943082922508304) (lf 7305793456577180106802) (lf 1677910023)) (node (lf 11806492703664705601568) (lf 963875879145439276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 1004410480452206634) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 972870987395973132) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 8707755018878469062716) (lf 1564815)) (node (lf 15906414733) (lf 927841584031383604) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 1044957721713770556) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 7231889370199221420052) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 972885282792177702) (lf 9731907717)) (node (lf 1071961176664260750) (lf 1080983764853276696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 8855419056655101018196) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 6936642379230459625480) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059465) (lf 136352529055788) (lf 114361826246704) (lf 114908697059465)) (node (lf 103916399648939) (lf 1135023662652096540) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 122610043158540) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 7305793433487435923464) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261025489527685140) (lf 783705503087034384) (lf 1098981675520393276) (lf 1261025489527685140)) (node (lf 1613893) (lf 1117012562409111596) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 107764957872176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 8560090967907697573900) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 9298275985030361579536) (lf 9003056046445689634876) (lf 319523)) (node (lf 131405666967751) (lf 1080969471201902644) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209264) (lf 1099000917779185732) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3260741) (lf 846777894948012052) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 9002857866071852417044) (lf 1597573)) (node (lf 1908903) (lf 119852807585816) (lf 1044953873959944260) (lf 1908903)) (node (lf 102157552558725185994768402) (lf 7822284278442500816950) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 122609641062482) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 107212047745040) (lf 882806693443436586) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 864786790262095900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 1004396184519131144) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 936842190108573704) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 138551552344116) (lf 1098987168514752560) (lf 12013723795)) (node (lf 33539064438813) (lf 100059182432300) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 1004423673115541524) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8707809033486695284744) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 14497218744) (lf 51129237020685)) (node (lf 7047012361) (lf 7084387489496965791790) (lf 7047012361) (lf 7047012361)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 7305793435686459179020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1098992668220751892) (lf 1122437)) (node (lf 102266259726474) (lf 105557411659800) (lf 8707908146763358076998) (lf 102266259726474)) (node (lf 8929206032956583854226) (lf 9150449853951027707962) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676543674628493180980) (lf 127558315868264) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154255887) (lf 113254932701208) (lf 936856486041649194) (lf 3154255887)) (node (lf 11363716799950764785684) (lf 138546787024924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1794139) (lf 114362028195848) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1098953083654111240) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 1117024662070427760) (lf 1098999263142838320) (lf 46732801187861)) (node (lf 138551351550138) (lf 1080963973643681836) (lf 138551351550138) (lf 138551351550138)) (node (lf 1941733) (lf 1004423674323501094) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 936830095748923404) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 7896026197850478526480) (lf 1099008063799459948) (lf 1319067)) (node (lf 14027415693) (lf 8855392014166615818286) (lf 14027415693) (lf 14027415693)) (node (lf 16175177963) (lf 127558315606120) (lf 16175177963) (lf 16175177963)) (node (lf 3162419) (lf 1044953870201847820) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 1044926379994775590) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 981890277923356696) (lf 1099005866923688040) (lf 11068532865973856059404)) (node (lf 119311307530437) (lf 8855419045659984740416) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 828739306377019400) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175854093) (lf 107214061027372) (lf 103366441533488) (lf 26939175854093)) (node (lf 12953526455) (lf 927847081589604380) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 860280996711710732) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 1062950676256882696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659603) (lf 783705503086903312) (lf 9002893911361545863218) (lf 5838659603)) (node (lf 869299194305118368) (lf 1135012667535654956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 1004418177033715754) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 101164465389580) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 9150512881256066826256) (lf 1044949475376562236) (lf 2214830105)) (node (lf 1062963874826322060) (lf 1080963973643681844) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943791) (lf 891820491177246788) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 846758097833033748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3539321) (lf 8560181054193896308774) (lf 1812045835)) (node (lf 62125695688749) (lf 1135043453861691416) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206549) (lf 9298239993616737894484) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 972858892499451912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 114909770817673) (lf 107214061076526) (lf 1062952873400696880) (lf 114909770817673)) (node (lf 138001394393259) (lf 1080983764853276700) (lf 138001394393259) (lf 138001394393259)) (node (lf 23623073824) (lf 1062972117002059788) (lf 23623073824) (lf 23623073824)) (node (lf 1139548161054703836) (lf 8117450172732132589576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269787) (lf 864770297587662864) (lf 945863686236028996) (lf 1269787)) (node (lf 1630279) (lf 1135043453861691436) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 122609103093808) (lf 16175145189) (lf 16175145189)) (node (lf 3490073) (lf 891813890684928012) (lf 3490073) (lf 3490073))) (node (node (lf 1867908) (lf 100059182235672) (lf 8560181070686570725444) (lf 1867908)) (node (lf 8781650092566125297862) (lf 981897974504865844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449)) (node (lf 3424585) (lf 114361558532116) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 972885281584218132) (lf 1597579)) (node (lf 1515657) (lf 95661001654296) (lf 8707854102468317904964) (lf 1515657)) (node (lf 120410953392339) (lf 9298023804341949300790) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 122610312151132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 878301992559493136) (lf 990893084500525098) (lf 80999653353768227677749252)) (node (lf 133603213598867) (lf 981880382318559260) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 860285394489851912) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121530463204868280) (lf 801715503818473480) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 14497218608) (lf 14161436819)) (node (lf 68723839311925) (lf 116553870114860) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 1062968268442927112) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 837748699420852240) (lf 118761350168658) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 7600923345159537033262) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 122608164470844) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 8117450174931155845132) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 9002956945263654748180) (lf 13221601413)) (node (lf 1053944579064422538) (lf 136347495333912) (lf 1062964974739882066) (lf 1053944579064422538)) (node (lf 64327672045651) (lf 8855419042361449857082) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 1044957723861254236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301985295) (lf 131954482479128) (lf 9002893906963499352106) (lf 5301985295)) (node (lf 11437512784544503578662) (lf 954863182198259740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696388745191374874) (lf 122610043125768) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 7748434226463977652232) (lf 16846250203) (lf 16846250203))) (node (node (lf 10000416900) (lf 79168327057424) (lf 846777896961278002) (lf 10000416900)) (node (lf 516155) (lf 927843783054671916) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8707529812508821061644) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 7084387473004291375120) (lf 7748515319844572790844) (lf 1826977)) (node (lf 15906463885) (lf 9150548926545760272430) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 882810542942093372) (lf 16980517101) (lf 16980517101)) (node (lf 3375413) (lf 9003056020057410568204) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 118759605190694) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 954876376337989656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 9298276011418640646208) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 936825697433911304) (lf 16712130803) (lf 16712130803))) (node (node (lf 82208726765350394861289480) (lf 107214597963820) (lf 13960151088) (lf 82208726765350394861289480)) (node (lf 136352328261814) (lf 1116998268757737500) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369885) (lf 1004406080392364044) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 7453331357280361742344) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 864770297587531792) (lf 9003056040948131495986) (lf 12282159239)) (node (lf 565315) (lf 981901273039798316) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044957720505810986) (lf 1908841) (lf 1908841)) (node (lf 3440913) (lf 114358604922892) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 9298113855443775946768) (lf 9002956967253887303740) (lf 2214797329)) (node (lf 61028197556295) (lf 927843783054671924) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 122609506746436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440961) (lf 945837291111579668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 882798990016774186) (lf 5033517067)) (node (lf 35737416605713) (lf 102258474057756) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 9150666044325327929434) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693423836756623464) (lf 9002677715489687502856) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 936836693155233928) (lf 1135014320159031342) (lf 114362363183152) (lf 936836693155233928)) (node (lf 9224227824150620029098) (lf 1135039055815114780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 1139544861982818492) (lf 936857583271591944) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6107389979) (lf 981863889644126224) (lf 1062957276547874884) (lf 6107389979)) (node (lf 5839052807) (lf 927837185984856110) (lf 5839052807) (lf 5839052807)) (node (lf 1925227) (lf 120959097602096) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 990893082487259148) (lf 3473693) (lf 3473693))) (node (node (lf 10847144912193109418018) (lf 119852807454744) (lf 8707773037675025088580) (lf 10847144912193109418018)) (node (lf 8781650092016033906830) (lf 981901273039798324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124957392) (lf 1044957722384859206) (lf 132507124957392) (lf 132507124957392)) (node (lf 3260747) (lf 1044936278552674324) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p39623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c90753758e5a13749af937383ba4dc641d81a10f031f9c3c0536f8342094c0cf536d83d24d4a9b5c40b097d4da635c82fea6cf4bcc0cf437580720dd29b2c5cf0b9a146a9b1c72d09f219dc9b0c83310df21c4437535f83ba137427c535ba6b64d769ae8199033639429aece79032a398a9adce6f1cb2065c7735251a09648842229250a6b31c3c37b44358c3a10d29a5d34b15be2b4c1858a8ca3bf347c71884451bdd405e80b91df088a47229abd10b1fd211148954435823e10d29aad2e30ab2146a9a9c73509f24bac1a8535186d6166c28d534ba6962d541868b4686030d1c180479f8fb61e7a9a7c4f109614d3627784f1086115662ac85550e410a5e0f98296a6970c5c1908c36a6930db408a8434a68f1ae4180534586da10d29a1c51b0b161be29a0c3690a9e0e32130c0b704c10c0e1a38302a67f0d1c35c8302a67b166c048823ca65f1c8c31586dc84e30d2c1384f938a7607da7b4d32f266d3d1e7b48f531e8e09147c94f53a4c209047a94f699e863d641248f68845b07c403c822ca67709b499cc5db0bae146a99bc1f100f208c28f9d337242e0e5c8f9479784961e5a99bc399072a48c299aca0312a2027450d533384260b441085331875e0fac1ed532fa4fe1d42996c041027d4cae387869ca6531c9436e5327868e183c3098304a64b00bc98f5323868e183c30982fea64307c403f8230a63f149c1b847978a4e16141af81f100f200bc118879706e11fc641687f0a63b14ec325476b905a1daa98dc03d03ed4c6629986f10c954c5e37987a588d219323cdc35f032e4ac496c876d8fe61d863ed876c8d8b144428986c48cb704dc0d0415583ce1cc42e48343016e0b844178835110e21743c187a5110a1d8442d931504c2039407385ed0bde08a42a3804900f2009c2c2851f04621e743cd882d10d21d1441f878f001e141c10181550cb606d438681770d420c0a98ac5c9068609f405b825ea627031407e53118e520d3a987c73109f54c360f5835aa4fb149493e476782021d9a985d2fb0e414c261b484f309e20e42345c68b0e411ede03f822e820321e43db40fb820206ec07d5307823e10e2160c34105814ba619e92e8a60b0da402c80d107214c0e44387a4a60313ec0cf92ff90624bf6440877aa5074a0c40252fb8d6a1acc28d52f983d6031407f52f78b26177a1aec34505b20d7297ac34506b94bce0d880e4a5e305f426043fb89e603441fd52ef8d76109426452ed89f64bae3f18837907220da974c1e906a54b9e357817f05d14b961a386c125c7173439052e189de0d1c3618720a5bf190c37d52dd8c3a047c15252db818a07ac07c52b98a0e4ae42d852d9855e113c083813c8a2b023428a8511047e0604011474d90f61d32960c5d30bf91ce639c92c0a5af160c8c747398e723b4429e92d0a5ab1ae439052d39032221c3b752d1873245e239ec6d30b611ce639e853d0e714b3e287850907194b262d692bb8a0e4ae642488791079467e2f185ac8fd7160c2d6473da576143c01b80230a6e46a429e91790a7646ac28e850b25923df401792b9259603548cf87eb0e7a1ec410a905f21c60944145825904b608ec84e519f86be4ac41b88ffb088604548cf52cd8b0a092c2d652cb806e01c295cc537257246a2964d2bb006e4acc8cb52c785ea074a962c78b10914b0e3f6884d90d2213295fc0f1015d4aee02b9185072614f48bc4797a57e1e5a39cc73922f11d0e3a188650c6d4ad6337816305a11fee28682ef054d1ce639c92bb231d1ce696092b525861fa439c87fb06be1424039801f00320e4c8c2838d07ba0e8c2c1853723514ad6017802b1efa3b4495a9196a5874b0c29d91aaa5870d7c28e837108764ac47fd801d0026051a960c531234d4afe43c87e8a57b3b4406d90e2a577142400f8019232e14c48d38393230a0fa41c652b98bc6438a95bc019002601c295ac01900264ace0798070a56314a4018844f06e14abe2f98720a55b111c084813ca55719bc0b184a4a55307740da84f90f06221c417476990aa1da2953c7fb10f21d42952c6830e414a8e0cb80a8a543054c32b8173253f19fc94ec777107221d294dc47102854a6620092978ba217f294ac1bb037209c438b82d2a527174c13852918682054432c82c30cfe1f14443886a82931adc2644143829200540a1528f810a02ba946c57d0b671a2439045af8b6613fc2d7528b822204fa944c5830b610446088810f03a50fee2ee83fa84df0d2c137528789e617741ff528589e60fea3cac5310a7648923a5c74b0f2949d693a8796a507221c42b528190f21fea3fac7390fe9000600280010a8e080293fc8790f2d49f636a85b0a4f702bc00e813e90271d0c40948478e7a211a3ddc7430f751ee629e81f68f1b1e3443d87b8a4f316c493bc7fb24eb21e4424527390f61e32400c5310a7a14dc911426b869609aa3a3c747100149c6237926e8f1721e43c5526f86ce0dd2936c83524d721743b0526982ba0584011415b82be056c011435b868a0d6a1a8c33d06a130ce08982a48ca701b4037802281bf027406f464d8ca614343264b4398660c6c1848b4309a22d02619d26918660c442688b50986713446195269969a30c61888c30a4cf3dfc06d8ed2a4cb044c931c61305493c061c983991e01262e13d828513154986129824f04923d0a92fc1e9069d) (ReplayFast.packedGroup 6 0x506c0b9816f180e018409780ff25f203ec60180b1038603040618b87015a1d2401185cb02fa108c1f28c0b073e509636184cca847137c393809d03ba0c1c27d8831106a4bf493581a3036201a40705421860e137c9eb89ad03d616a41a2872703ba13ec4198831106a1dcc432885b0dbe1b8438486a50d4e1a8c2f685e9181609dc2778189170e03140e9814b0a42077448989110ac620f44318635147e04bc0b7541f82f206829ebc1dd050602749ce93d7106a06c493580e4a83b0884300541b86f219740ac848ca8330a149a953d38b8e4f4aa0bc01505494f861a893e101c9505635e8181053e0c12a09c0b901c1504696e8304a81f1df4a06c77302dd220e0c484ca8f031e04441417f82fe1abc175540b83461dfc0725409899e137437b863f1805501e0a581d2a80b08ec18254038ba2031c94c80fd077e4a12a00d2f303454ffe3378720a7fb4bf40d353fb82a605ca9fcc41f09894fde0be84d90d4e13029fac3a709954f5e0ee93d6a7e70e9c1fd53f1874e4fbe0c486c309954fb638b84a68be30bac114826e8bd717c438285eaa7d7077427d53e983b64f9e3998350a7cb1b7c38485eca7c702c40628b870b9208ac12f53e18ec61f8a9efc0c504dd4f7639a8350a7b7170432386f6a7b3065c7f253d7a73a4f5697f81a2a7a702e41f253d182f6068a3f3c7350fcd4f3e35b84caa79b171c1bc83e690c31f9443053cba5fa1dc29e4d3bb09f94f1e07381b302e54f160ba8773278720cc27e53c18eee1f8a9dfc37907354ef627d93bb906e217a980d30101cd4ee62e9826ea76f177413753b5900a0f9a9d9c0e90eff49ac3bf53b190261fba9d7c4f9275b1b7c9d5c86510614ea69ce93a7a4da039a9d2c7f10f0d1e7e3cf8788a747210441753a1816e039a9cfc46b02854e663a4882ea677014402981d2a6631d143c3531f836a2112988c0e50bda4c063b28860a5c7215428352d98e4e137c27c52bf88863f62951ce551d6a092c74652959ece44e41259086a4bf216c2f64f538ba609b2446c7d91075222e08f861d054d051e008801b028d22260ee939882ab0d1c0aa488786d64cc2442c34b267522060ee930090ff40e490d487d849a3d4a43dc72d09f121e601692a28e7b149439e40df83b2037a438c6b525c509861a1826090d30cf4988485d86be4c7a3cdc0310f351ede2c487b6907306f494a482d80664afa405c03125b10d4e19e835284bf0d0c12f423183e208c2117c1f1045d0b0e1a082c2840707bc10141ff83de07fa100c1ef04010e8e1b183a2857f0d0415f42638686098a14cc1f305311f9e19e925e869f0cf41a7437186be0dc220cc36508310e161b08384882b0d9420a441d86ca107220bc365082d1e163f387848fcb1f9c3f247d98fce1f623e6c7e70f991eb63f387ac8ecb1f9c3b241b5907206d23edc83910151d8e41c87628eef20e43bb400f8fb6003a3dac7db0f691d663ed87588e9f1f6c3a747bd8fb61ef23a2c82d0e891d5e416875690b7217442d480990ba20223fcc85d0ff11ea642e87a8902f21c440b47c390e21f0a40ec87110391fde43887f690cb220443f4825910220923e8c8810fa11f0644087c09083221c4204749910e1d22411c887104520664438818900b221c40247cf910e1f3a3e2c8870f89215642a88648d6321a4358482b90d220aa3fec8690ff91ece43487b28eab21a43aa47b190f61ec241ec87910791cde43c8736901f21e4407470d91121c32422c88d0e19210e445870c9083221438646b190fa1ac2283c8410a0d20fe41f8506907b20f42834789908a141a3c3c8430a0d06d63c381b48f0b1e240da47838f0a06d23a4c7830369003e3a4800e8e8b1d1400747418e82003a39fc73f001d1cee39d800e8e6f1cdc007477b83ba13ec41888810ef605ec0d0887f0d521b7441788870f9e0abc1745383875e0fa41ed42ed867e0bb2173c33f05cd0ba619f82e885d70cfc17543a186c60e821d2c3630749106e1b2841aa6d307a49c14375868e4da21b3c36706e905262778148a68f0d1c9a3539d83ce4c3a974c73525d14c862c49320a73707ac98953078c3a4c1a958c35f25614b3e02b92cea5cf0cfc97352ef89de4bba949c34b252549c629792708f2b14f43ca426d869609b21ffc4f307fd131627784c4875f0dac1d743f989e60fe21fbc4f307ed0ff627983fc859f0d2416742d386920b4a16ac34905a910c61b68430860b0d1c18242ff868e0bfa21cc36d087110ce1b68432871f0da41c744a989e212a2253c4f1094d129627884a485a30d24168439186d20e421c6c36907190e261b4838887170da41c5443786da10da250c4f10941128e27884a286b30d141ac4357868a0d5a266c4ef0999132627784c8898f13bc26344cb89de132a9c3c369270d4d361b6934ca55713c495552b586924ad29ccc4f9106222043bd833f02f64aa40d180b1012a03e29cbc16f272b20cc3b9c8710ee54e4e08a8146a723144c3254821907220823e4c8710f914e3e2e985faa71b1fc4433538b8ed6219a9c4c5b50b76146a9c3c05d0ab60e429c2c0cd0192008a9c1c73509f14e067f190f3032a3d929bcc73509ba04bc9af92ff26f140e681c84470886407a81cd039089e482a21ac36d08694dfe190937d89ba4db29bdc34b018a4a4a9bcc1db061a4dde0bd81a0a41b111c906520f889e)) (q (ReplayFast.packedGroup 6 0x137c3bd4ad38e4e515c4b58ad30d52079c569806725ea0b5c563829328ba06bc4238a02a8bb0ba4a1387d6a8af1c9c03384df28ae1dec4e2545789be1c9c03394570ef63102a2dc33f0f9e1d24174814b05220b42a2bc4df00ce1c9c3bd9421168d4f969f2945715fa25ac1418a8ca8b3070c26554578e4e019c0ee84df25b21dec418886528aa27ac4e289830b521b7c37086a70c5e279c4ee84e527e2101aa2ac1dd25b220c497e806709be51545b9809d034e04b45395455a7ca019ca10945516a94fd6102826d04d61c5c9fa545589be50840ee92d910624bf4419877325ea0b5c50d8b39025a05440d380db02d5514e102827127eb072416953e58e4e1b1c9fa8adf15fa25ac9f284cf09a62be41ad8a8d067216a436193f10312203657384cb0172171c1cf880ca8a3156c02e838ea7cb079c39384fb106220d4432885b27ca2a329dbc0d1276d513e05194018eb21fca9fac1dd09be4b6441892fd0e4e219441a926b10b64fd45aa898325ea500416b933510962ce2a26c7450f39507e095941ea857177420353f5a7ea27ac9f2c5a927c94fd604e9400981f1ff439f4bf180c22e1e0fc855f044d2c9e8f3900f089e470255ad3ab09f1215e0e180fe8f5b155c1c7421b8d6e4fd20b3c1dd025e1eb49af414582260512033c16710ae019c55a942b261a2fc4593832104e60a045c38c0f018a174c94985ff04364592a15d42b164d512e11d82370b36220aa24c50b047550ae55a816710ae019c98690ef06422fc29ffc53126354c4601b91218a6e07da4d6c8251061059e4d6885700ce059c5f88b2704fe43bc1908ab49ebf171c05c93109827142c98d4be58a6e170a0b3c9ad10ae019c0b38c0f06b60d640db81bb164e2f9413a8b870ba64a4c10d85fe97cb2ad44d68b27013a215c03390ef1ebe0cb418b8c1317ca16fc99f92c10bfa02142e6823a947f18fc9b24167956a019c4d688570e622c9c04e82831ebe43bc196831718262f9451f835b036e4cfc947803300763aac7ee816703324ffc890540d9032244641784fc90af244420288568f77053c0a682970f761d02603c17b2819215e60788572856301c5f8540d8632503242bcab510ae303aa15c91100ce4c329eec15102e5215e4888067164e4c345f88321285520362f6928307c91eb69ca81748ecb172405b880d100a1d943d6885727b9511e2e480b7105e20d4981926b10b64f7698a93dd01c9511638786fca88716c4a20c75910a550fe3338720a87b172c1f246178c2e1c82a1dc5cb04bd50be0208f92a7f314ec02181f6a7bb092c2f6537f808207da9a9d38307b1302e01780a69807015c0384bfb8d820c0a5ecc0b70b924c4248ac8330fee0e6a488cab5135a2f645f8873503b2019c5fd8c13122216fc60584fb122a2f9435c86fd09d6300c9fc937f164d302e03384cf09aa1bf435b8c0a922b0c340bd8bfb182616fc0ec8067122a20cc417883110761fdc41192fd0fca4f7413c8b87271e157c2bb857125f61bf426781a30342036ca17491192220c845934911935a303c142873503b224425fdc1d9064a137c9fc935297b307640338a3f06b20b5c5ec834102a250ec607840117f601a405c81730ede1dd43b9874924d620cc070818f09ed50ee5ec943982a250ce398884682ab09f40aa54318e220c0aa0ec17b281b1aa417554098b2208e2a01c21f01f51fe63fc8834a7f309fc59353e390864eb640e848c8be301a407340b1816206c42f84c0785022c9a489d3c90bd92446a1493e690970544423c1e700d21d6e27e939502e5168e39893ad27390f8e423884a81770274a194067a80602ec19886b917e2019c6078ab503ba1d6c5938307122a16fc20286010bfa4b042bb9365170e502413993528177500c0338c0f0eb607ac97a85bf080a5072033cb2700ce0a045f8875b03d64bd416b8bd9147e500c1978be504ee2e1c0628731156a0c1c05d80ff2736086405580bd84d609c42eb823c817705449ff81eb03ba100c5fd84fd10661dcc40e817302de506c030812f180e222496d8c0309aa0edc60586b727f1019e55a830728622ad4a0181dd0eb62c9c183832f03d62f9451f92f505ae2f640a880670e6213f4419882f0ee64c0c0b993e300c203fa033c17b067e1cc40ee89131222100c5fd85c709fa20cc41788350ee620143a4885b02e605bc05d80bd0bda17bc0308067024a168c1cb8889001e0f8c26a880307494ffe0ee84cf09d613ec6018833025e50323afc7730ebd1d6e4d694032872303c55a8b27013a076448a85bf25322fec05c943b04fe09d45f88b87068a0cbc2e9938f17ca28fc2bb8571067e05ec97d806901c21d6c3a4815302a2301c5ec84f127fd50eea018ab5164e02740ec830701ca1d6c93587cf106a1f849ee8bf1065e2f9451f833f02f61d240a5815302a2301c5ec84fd0cde0b5c168870105220ba2a1ccab5164e0a0c398809d03b228fca1bc06901d250d693684fca8670a0c05b822b01ca4c54981875aa86350ac5f8542f89d213ac6058c03073a1abc22284bea85b50a49ee542b8e66076c9f494298fc6509e41b84fca84702fc1f3542189be4f5aa01cc13156a2c9c19d83392842303c51f9423135a10145939421181e28fca1189ad09be1c9c0ee84fb106620bc3b9881d03d64bd416b8bd9147e500c5fd880502a20d040f581dd122a) (q (ReplayFast.packedGroup 6 0x84ca8b954d195d32ae6558cb79bfa32dc6698213042a545c6eb83c52a9a37ca674c27504fe2e9a65bd5451bce0f147104cab9bfa55146699527042a32ac6f38cc51b06391467980450a7a036c1288e2107820ec471e8e0f0b0601ec051875910a61cf4724926f08da38d2655c71f2a8a334c2fd81cf037a085407c8d731aa216142c18cb719563514a908d749957178c6554cb799ae54846744cab99a608546f880db195632dc1d88cb29be3084ca9295351b1535ce66995171c020e5c6644d519aa2147c6698213042a545c672954d1ae6178c12885ac9aa3334c10982152a2e21443ab8ce52a92552c128954d19a6545c6578d5101b65484051807b1be155361cb8ca2aa9321443ab8cd3042a545c03c824b01465524aa5cd73072e326aaa4c213042a036c65155279bfa5514a938de707863882a93ccd3042a545ca9383c3196e0e5c6f94ce599160e5c67255279bae334a6feccd3042a551466995171bfa549aaa3c27d050a28926fed54519a6545c1cc83951bf9551610b8cd2aa8714b4236926eaa831b4c944553f8d1e15f2a9ec469096954ee2c4879f264154d61a383491356270c14989b89baf545c6eb82152a6954e64b89537960609e458d55138472544c11b5535872e32aaa99c10d0e6d54c60a994a72a5f4a740b7552d850a09f45d0552b8a2e192aa94c0db0e6e1d4404f5527998a0e4c6575525868e0d241a582a30542144c00d8210aa4701e40515521868e0d2ca8fc59b012208faa8ec5851079546e2c483a2a84f509c3e55519817e06d2a8bc349069654562ad805d0421544e288951180320842a87c057071d541e03f8589074949c624784ae8eef1f2c3bb816e9a7b010c9384d398bfe34a61e585fa9a4b0d1c1a594f29a470114690c53d24dd33ee1a3834b2811334e38f950719f6334c69e95051a52348c690824f1a4a34e42fd85e3164934961108d24aa1b2fbc13c8b849a83147c8cf4d23868e0d246914cd399f60d1c1a495051a52334c691c2b10556350469195098c260a8a669d50b19a633eca828d29032a0d1455583471a525424554830b14f5542e29b931aaa130d1c18683211631541e0209507224234f2a83d42f1a820d241a394691a461c541a2859f2a0a34a437c82ad0daa2fcc55b8be7861a2f9aa82c347068a0cc2a81d441014d54061718be6a9ff08842fd54fd80f2029aa7dc69305bd53e6297926ea9ef14b432754f595562aa41878ab6a9e7021411b4295852a20f2a78c197155d4d262479348a9df123ca76c54f071d53ae29c846d06cd53a6021926ea9cf181c31a547d8b9251f29f0c73303ca0a149f0442f8a260e3421784a8a9cb15ec2fd46178c36185aa71c65905260afa36fc6a90dbd538631f8647267150f605f943ca8eb1c5c2fd546389a61a9c39381dd25b20caca31481f811602041eb480983ce02e4a3a84fc8e0b02e440f8819101220bc1f38705299d537e0c486c309915376321869aa8cb1c9ca3254db83c601a49e254d98182030c01154d782f61aa417454d58cda0b52a69c735299d53460ec882f106a1d24935818d01c1533e0f384fca99b07aca65c2dd25e95326196822b2839531e19683191689531626f81a2a987054c32b848aa9831f4438654bfa22a0e5488354bda7561b82a5dc833106a21bc42d867f0e1617a23e6c4fd296e1f3441d46798cb219e29eac1dd02fa13549ea84f8a973100c1c654b782a2196416154b5a9662dc426a8a8ea967134c26f8a88a96316a437054af82c612a2a56c4d3140952ae35393aea953078c0b954a78cae19ea918c379246152960a88153166504760a894a28233047408c81d2a9471cb43adc1e30eb552860f0831f10d14f7603493dca93f177406883fca93b4e3431853cb82b24f2aa4dc22b02fd526604294978b2208eaa4ac6130c9d524e0be84d70cb552461d6818928960c0aa47c0b903b24b64a1ad26d01c93d7e39881e71ebd083e066820f04e1039e0f3943501cd523601980aea767107c2525399a76606720b5c153273213f206cc17b067e076406c819d01ae036c3c1877302d503663be87790ee61d2406c816aa8f351e40c182a0a91714cc32554898092080a9f2c5dd27c9521e0348172a8f34b74a3c82a2a90b166411e5483834206bc0b55481825a075c0d0547f8d4e1b7aa3ec27d0bd951ee3bb87caa81f503c0d354798c361322a3bc03500e151d61f29473901220d2a38c29325cd51be14982e8a8db136c0f19464a8d71f0415d546982260a82a33c163094d519627c9463a7561b72a30c0b9016e2eba9d7c727275d517e1038270a8ab4e1413853e581a209c29e5c65d05814eb61fd933d276d0eb61d681870995497e01a8071248f006c09f4be58c5e04dc8254ad3a7960672403d3ad100d1dfe073877f0341203616b92f48f031e040d147a78fa21e9a3afc1750ebe03823b2c7730f05168e39393e515a62f9457e896b03ce203455180b704fa2a343b285a3099e134c57c86c303124fc42658ae7073e50f2406c727151a0a0c2d485a3099e134c57c86c303124fcc40645a38b520a0c393939d0b4620d4384925e97cb2b4c9f2806728aa27ac26f81dd0e4e1b1c4c185a925b220c443286df0dc21a84353862f13ce27740c484e50996491c1d58be4a8bb01242a39330a8af09f45894c37807602ba569c72700ce2b4c61b8adf0ef7) (ReplayFast.packedGroup 6 0x18243ec86310c6a0ac471b8dcf0d8e13c40df88298676532c259482783c656aa405c24b29f9182630487d98ce613c4ac746099a36392c02686050a520dc43f788550c6252b4ad28e3e809b2814725852906e21fbc42a87e902021fcc09a8c8909e213bc716836d260e36640268d1b022a10e4286937e809b181c3b0852906be0abc40581070c6e18d40eb817d0c120a6414b84d9097e0c640a8882710521f243ec8785296e0134a0e4a059c9614a41b887ef10aa1fcc3b084f109de55bc716836d260e36643038a051c7e38dcac68d1b055e202c26f8636ab1b116cab94a059c961fbc42a8529140a1b1cac684551c6d563627784ec940b392c27884ef06da4c1c6cc86070c6e18c450286732b1955be725852906e21fbc42a87e9101e181420a841b0212346cab78e3f2b5e18c43398e3708d64d3aad7c13502a6078c39395a7a72e13e2ab7ce4b0a520dc43f7885508121814ab78e470a520dc43f4880f0c0a106c084956d1a3555be267852906de1c4c27884ef0b3e1b4c37b8c730c6255bc23d4a71889e110c5388d1aab471b4c639534d88664d3400a850d24dd56162309574ab0313c4279956aaa6b1d0c3f74ae989de065c25c844115d14c7e28982a488c7118cab952f1808a07da662c45706cd28ae1258cc493ff54d43f9448989de2bbc26a8c72890f13bc27983df8122166c1d741918de613b209cc613054d04d64ff84cf026a38dcac4843b08d6119c22a84690272346c6f48e2d1c96042430292b10fd2203c20d86a707be384497883bb077a208c7238cf5105e1b3c0c884f887bf27fc71b95890272115471684691c9618142358d1b021210ec2338de925621fa4407841b02fa04d4353928100620d7c5158c8909e213cc71183c9078e33d4723819100f61b3caa883df1bfe4e1c69d838b03de011c39b43df8912121c1f083df263d527600c80ae94ef13c42574a71aae638b2502c4f109de4c1c22f8d99055e346a09cc43b08d6119c22a84691a3637a47168e4b00624ac40848138826b27fc09a95a71a36568c72384cf09e6388c1d983c90782384467a8de90b0600b403d85272b020dc44fe8a5f0fe61fb40ca8759109a4a242d593d70b8e561209dc3c11bd104d64ff813508d238da09ac9ff09d628140ee84ef14e210ecad38d1b2b46391c51587191c96149453b86730d2e119c22a813b1bd238b409a885d08225272ad6c8550c6129de4ff84cf145629dc32b95ab8e5a13e4ad4c83310de19faad3c9ff2b4b050c2358e36827710ec23384551bd238b401885290212181409d55a393fe0f1c71155998a764c6aac9c591047a564600981f6a95b1b4cab68e469b0b0bbc19949ff9c7e13bca568db71c7e1c4c0e881bf2b32346c4ff86f72a16087c67a8d8501f2331c0cb80db127127feacc8d1b1c7e13c4277853b263633d40cb89ff09a256442779592ab4313c42779570ab3f13c427784f307120e2c2888019075d56761778330ab370b5416f55998e2655b4acbd42f0ded5656008838a827704ec9c5d38b0c6d52b6a5684d509be29c2ac9ca6509aa27f2ac8c6432b1f12cc71b558d896238da515ca2b1b6d562e34c84b2a87702fca1d558989e212bc71b558781f2101aac2c731014255640ee82512b074eec27d476d8b7e17ea09cc76d0271560622784451c9655d4716557f8e624e749ddd3bb0bdd53063aa873ea4cb1abca6094709457361438e81d109e2084c10f8d3b04e2331c515926504b633d46af8085292e28542fd827714d9499604a81d109e206fc03080f901b6252a3a5c4f109de13cc71b8cbf0aca15a41cc83971c36378c6fc938707160e2469a80470032006c288851303de0ebc21c8e0b1c520f041e183c506c638cc71c8cef0972160c013807b074a200c3a3874b001e1e1caa48109021a181415e8d151b26499471d557d99ce33d2abdc25b040155e608a8438aae713c42779572aaef044c99655758c224d32ab9c115086555c61b69306aadf19cc259556d8a6e4dfaab5c0570715339e27884f30726339c1cc838b00ae3232370c7270dc155a6577956789a62ba2ab2c6c303120c0aab1c5831baf149c6eb46098c121aa414c556189b618a443d93610cf552b6a5689fe8ecf041c30382af02761d9c14c555f81ee101aaaec04f0401213e282841a8ed7111c3028109032e1cf44248851109e203c3b58855083204e40a98525088e181408481970da604e4a518630aab71adc262555980f6028aaabc7212aab12d433184aeaaa7151c0248200aaa301ecaa7c583074555362c2824b266d552e35c86f8aa93151ca445545a4e61ceaa9ac7610275549e33794aea4f301ec2c1927907455496100828b0f671ecc3c753178d264c5aa90c52d0c221a3c3274e49821a182c20d4e218a661942700c00b053121de2c285b08f7b1f9443b476985321ef43c4407d827a1da43f78370809b07bc03e804d001d37f602f80229aa3354442885b099170d1c1a482a30a1a322c98d8ce099174c6c6458cd89be7329c1cc8dcc9917087c1108c8b073233ca6f8c5850b59375e1b88d75a58616b26b9c44306e135463f892b099cb0d1c1a4950899a70d1c1a494688513096c1444cc58b0a1cf2657c07b0b1232ba65bc07b195f12e41d24cabaa8a334c6558cb7195e33cc10a8027198932be6698215195632dc6699517195e009c6724caf99a6)))) (q (q (ReplayFast.packedGroup 6 0x2bc4719843d05c21e5a208c157008601346f184111263151c2a28e2c8823147c6368e3282af092c0f88043009a147c243958d0a8231dc4988de106ca104442481571ae124c602680432b1a150463b851f126231b4301942f1c6210f430587971b360b845724c77809a151c2a2942f1c4531b6017835f0b0a092c0f8883f107a4ae43aa87e929fa13849924931a85e390a2a0c58503e2147c2a0835f08c6357c71584430c0a4e9499245418b0a092c0f8851f1bc215046f283650da6181495c446386be112451592c32649010e9fc804308de38ec021846f090e3564021847508de118c0268e290c0a0d942c2824b03e2147c6d98e3304261b4c69a8547257124be3168c768eff096ca9246cb809a001468e959f1c060e4c71c86cb1bd913fe64383931a1912ee3f987592a4510462c2927f107a5534305860505c236445788dee881b135464043818b7e0cea0abcded1a9e16148cf4007822604fa002c15709fe0e04ab6804d0e3a17ec01780251a1e12ec0028de10782385a002c77f0a3e00bc0038003000a13c46ee8d710a82160c2f18251233e2124940883d074a1814208840d1bde11dc636477f88ea009469044bb9bda11d4690438182ae13fc1c084bb1c721b462358a76897755b427f441380e6366403d80791aa9103e2358696870313fc0ab804d0e3a167c2fd84bb070210ec23a84771c2a36246f785e304a2558a1c0cd0f0efe103c1c085e314ee35f2207c5830a3e13cc6bd8251233e21443ab955901aa101c70b438180820e047c98d888703160c03d83630a3e13c42778251233e1b444248851109a4a043ab9551074a556406d84ed0d8e103c1b8892f18da1044209838125721cfc29f8541008e4c241e08df4881f147c278840b081e1034498873f2572011c29f85470a8a4c2465882151a591dfe687809503a213c40df84ef1c1235dc2f18da9043e03e465a80db1c7d010e0218d208da3160c2778e4b0fd912ee71b815709fe11ac36884bb04a235f2368c5831c1512ee0ab84ff08ea10ec026851f1a1e12ec7048d771bba0d942f18d75264912ee38c862102ae13fc235869708ea10ec38e859f0bf6013468784cf012a07440df84f31bc6558c25d85e300c2561c6bc44bb80f6188428f86d12ac61fa43f987ed0bc64a043ac884d1af655441d29559014e49f425d80b903b21dfa725c84d0b62391e36384ec9c7f276c4f2840b13c138de0a184fe9b33164411e4d7387320e4c6fa95811971343e22f95728da30dc421d934f0da132260f4873506a64bac9b446d19bc638ec6b98e2889ff055c36884ff1a160e4c02646d18da2055a638c5e1080d1b460268d0d2b02324427f83991a1513fe1e08d1082af013427f81571a2e343c3688d0b18e23434643d58107323242638c3931a1524ce4998c708da3347c02686d11a2924ce26a8aec8da314842b28d130c0a10fc68889331a1a1514368493389e213cc1c4853f0da300341e185831a39159627884ef08ae4d320abc4ff1b32322436885650d96118c02687190d2e13bc6438e3b1c5212e44998e4702ad15966cc84ff19121b44231804d1c6e38fc71d85211c52181421d804d0aca0034723c5831c720f0c70d4e3f9c761c4c2778e29087e12e470d83c30dee568c71c4e378ce611bc9a746d19c161b2e2378a768703104c1c087368a8702e4073400d89720d8c65b87ff0e8e204c3c3800d0835150627884f30a8e151420acd2b270e37620abc43f097218142908363196e1ffc3a3885510261e1c3188415083615042a185450d961b440ab93e28e830d8c6db810d0e8138b627884f31a6a4e1c6fc4e2389e213cc6a193871c0937a627884ef2af136666cc8de9191138461cc8cc29bff13c42594de988de38ca6e7d5811bf5366653b8e329abf13c427985470a8a331e69b93871bf513fe27f942f198d340e21e8cff94ee378a67ac5910b85331e53b8d1489ff013421d8cc71a2e343c03d8cf51a3a13fc67f84611a16148c01783710fd21fcc3ac80a7033636646844cff9a2e344c25c84ef1512066ca598d090de22dc227fccc71a2e343c67a8d1d1b9e1fa468b8cf51a3a37a4378853308760ce46af8d1309fe340c1778cff0486340227fc4b91c9220443fe8cb709fe07dc012804506e2342a6e7cdcf1bd334241268d009b9f343c6cc8d169b6f12e47244d998de2203c940843b0672357c68984b9196e39242c48d0305de33fa6afc4591a2933d627884ef19ea344c30884391a3700547c94cf58b060d8c21d8cb725021fa49928d0b0a724bc2663c479191355b45384af18c262b9608982a694e302541ec4a058a761daa468c5330ed700dc0fb413b849653f4a00885c809b013471b84f109661a4c6db41358c0a4e2c956404d809a37a409a83c51c4504d6725804d1bd204d471b95811bfe33d427884ef09e612bc233845708de38fc7168d1b032e04ec708860989722b941bc8af0827713c4257846f1a36115c71684671c7e018401684870772357c723824b0b0a1daa09ac04d1bd204d470883b11c4504d667a8cc7004e01346f486091c9604d4277836300f6388c09d8e3f1c6e29dc22b846f1c5a346c30284b90212065c468841b00ca1d0640987408277013409d47d98e7e1ff4aa8460988765622026ce4b009a10ec538404d809a36dc015821f198d0136725852906e21fbc42a804d0c0a) (q (ReplayFast.packedGroup 6 0x14ec109821f28da41942a38049258a42cc042823b04b208043c7884d073235042c191baa58b151c12d858504024b146a0551da38e087ca8cc3991dd5535e1f792cea16742bc36990b2a98f3cb436b8f24a98b0e647d154ad9cce3cb477d8e7d005e113c958819505621fcc3b08759027a002c0535069820e0a5a832d0650da641a2a36ceed0da63b9a78ad4ad1e2a093ca58520996ea2c941958a8a9e2b52b4a3694b10bc62dd436a853d0a76087c90483991e2952c629e821f295f481c1cc8f12a95b14f410f91bd07323b82a55c01904755246046823aa8db1c4429d86f8a8cf2a2ca638b748e8307cc3a04135888e04d2a2fc3632a754f160f193c482d7078c0b55447819a517a5ecc27d17b150de1419446a86b077ca1b48878b26221a83bc40520ed138e21e84e2a83b1c8cab0541989a652aaa06c725296150160ee94c4a8031c9ca3653dd83be4f725f2c6c3292113862708be48ef70c543bd4e478a96391a408c1dd1021358e0f38d629aa713546a952d5868e4b529fcc02f06e14f8e2939288a7b70d0ca8c53c189d64f6a9d2c32d28414c1e0f394189c5f092c983415f82be38ba415c66f1055357e1908d5ea6930c64a6b532588b64d2296cc1dd25b1086e274821a9a770d7c99247b783e21eda23ac12308e900360068d3aa70f06dc0e180fca69b005c9b253098a7a4c6a983c0790b0a08ba0a0c04102814bc63379466a573152c2a68720a5671964160522d8a62089a8f8c085010209ba8cfc4fb28e60f9a83bc601079e03ea727c05b071510be00d815d085d392e2c983ae9c8f162c295851a9c7f154c1c64e3b8e3e1c5c2788161094e38de02c81d29c5f082c1694e238892113c8244e139c5e384c71183972409384e7098ef09c5f38bc7098eee9c5f388c8f84e2d8a8e0802711c399072a48b2709cf1107263bfa708c399072a41da704c617054d380e27980c703a537d60f0816e9b6f0da42ad92fa905752bc0b18459094d204626a84f889c712e46db84e310562042501ca0302662bb26f4c4dd2081374e6e98de917d604b45294de9826e04bc51b4dd393f22aac0998ad89b93102c26b903a856f0a4c15b4db5844235f6a8586009aeb175428d4d6384fa02dca1a939c9abf0a049f44d598172171c1f34c71aaa2160c1ee8c710b59355e042823c9aab1c4437b4d5382fa34d269fc1dd034134d60ee81a29a671cb4a534d1d9c2a121c6b142978c0e0a5a649c72d03c65034a614609882a347464995851a6633bc7148d350abe0014719819709e213bc2798e1b076218247054d358782386a699cd1d19260f1470d4d31901e1062697c611087134b6437867a9a57184c3254d2180664aca68eccff1927324c0068415042a0e5c6564cff88da29da66ac72d27a900362af8043082a003467f484f85de0ce21b3c4b9109e32da006cd1d1a660d9c69a8ce71a4211b42338d431a6e14843028d31078a33541d883c31a5e34fc2c1800c9a4329dc69a4d1d9a6a10542b28cff872634aa649c39308290d9e1b3855f19fe324c68e844f0426350a68ec2131a55324e21d8d1d1926378a68ec43b089e324c71d4cff99fe0d9c21d84152aea0e4c6f04cff86ce10ec2228cfe86cf14f421d8367082a10ec1cb8d1194ee32fa668c4411c51324e27887190d3212c220ac4150f7301143dc441599a2324c1cc84149a1b1a4c6ff441589e213cc20a4cd19a1a3342687c4470c6933de00d82a499cf151c2a28cf70a7e339c1098d2c9a1b560410c8d2c9a03190c19d4cf78a8e15146684c9389e213cc65893871925339e27884f30711334627884f31b4e4e1c6934c878d8e170c1e585fe98ef021411d4c6daafa338a27fc4ef09e6021c1d7404388ea13fc02183c91a2111d60a1804309fe0f2423a8df509e213cc1c48ae58a124dfa23ac04308d611d402689318726378a27fc043000a0134668814308ea339c671441183e2147ca8e40438e26010c20895970822010c00284ff15ca31dc6438041037e3e4c636835b1261321e38e871303a2071c98d821304e20cec19c850b0a1a0b5c9968c33003a501263bccf119ee1b4ca178cf898db393c72186d91ba92b96a178ae5037e393c72186d91baa4bd419d4ae5837e4bd4498c9310da61b5c19d8dd29263390436a833b1b9113fe2088043000a13fa2a0c16f27820d3a27fc71d0bf6013427f8d690a82178c6dd45419b6a13bc20644ff84264dfc286853d043e37a427f8e111bc913fe0e8871d04e213bc36884ff0f2e178c67b8541076e38923cbc4d515fd1b466b886cb873232722a0ce13097238ba27fcb71190209dc5e144119a2e010c68e84111a3e1b4c38986f709fe135468e804d0e3a34042fd85e315fd13fe68e804d0e3a13bc68085fb0bc63202206c40d15fd1046002959919a1010e002956d2a163342002c00500860ed4ab68d1080870134021800509fe342c1d88d1082af1174aba4043809a1b2c002804302ae343c20885410da238a22a0c605285e1b4471d441188220ecc6ef4411890e15046ac841108d619cc9a7454186be343c28f81f10b0a1b44714942f1c76110c99287e9126220f2208c51f1ab211ac208942f1ac510466878d5706be13bc22193250fde2154723863082af010c24381571a9e121c02683932b3e354a0abc043009a055c20886031bd2150471d8de30c0637a4714860b1b26) (ReplayFast.packedGroup 6 0x25c4317897a98bf2c6c3178b4c986704b406c440fa44e0e647964001800230cc2078f8b049e317a7c5c0011866103c7c550b3ab5213f27c5c7110a761be41ac8c5f216614ec2988c5f0daa46d262fc53122d5103e29d840e98b304cc54248838a16142438f915501f2380c06285de81531a4c25a40a58cb219fa001c0a90006029233cc0572681103e38886f90a1a142c298840f04a2093c1228f9123de42c40428d57282e19e462c91d70a16355c38883c923d20edc3cb88831901316612782511f221b4c8f483c923ad19e612782511f22142c12290b11aae1c4414085a923ae0f241db91e915c213544418c58881f1c4437c840f1f16179433c86d516520ab485982dd06b60b5c5bb8a1d03aa2cec0a89427256519e62f2840f18be42cc16e835b05ae2ddc0ea8b3b0cf247fe9b084fca1672ca4ac28b5698bf1e5410f85311e5600ac925840f0db2496c62f835b03d60f247df80db2165317e79591ff0a16142458d832b07923efc06d80a912ee1d4c20187b10bbe0964143440f843e14c429e8ee918be0d6c0f591c5005647bc8eb840f130a036cac78f90881f475c8f786d3081e47a406d83c91f21317e29891ef18be2dd45a98b250d9e1b4c50c94a103c24bb262fc53d0a62471410f8ee90056084c83391ef03ea14742f291d72b1a09ec1428c5f130a2c54062958f01f20754acbd429069d563e1e491e9076e11248e8885d25864f8a62fd1d7238a3ba40159067009207bc1af91ef0da647a41e48c5f1f220ecc8e8807b2ab21d4439b8103027d103e8f786d323d21c5c4b8862f0c56317c4bd840f130556368eb802b03de0d7c5ab8b1b0b421b4c312862f0c5621748f48b550fd21fcc1e482db107a1ed47c88b2d03f6036c1434c5fa3de471480991d70da600c495891e90fe60f241d987591f2255648e84c33800214ec6198531236530ce0008c3318bd505e388835b05ae06dc0f580af282e0c0242cc6590bd219fc4378858ab130f2407c5079818a09aa792c0db12e130ce38886f90a6207d492e8c33049a09047928fbd21920a0483c835b03d64a3a83cd07917e60c9c5705079865a0ca45554c338a62087c79481f50426143483c8c3323fe2ca4ac2c31d151d47fe18f91feaafb2c0c18f8b14a0f30d6c0f59079251e3ef406d8985216725541958970a0f306ec0db90790e2209ac864830304b642cc5838315162930ce5ab8b1b05620ab4315904d22ba2d5416d8c32aa3b20d48b2c85b0bd1317e29891ec800314ec62f80012a3a1c4437c855f0e2e1a64122824f04a2178c1ac850b22de3dcc84a80850476099c916958504fe55f44f680f322c9561662e8c5b0c562fbaabec6d322d20f248b2551d8a765472abcc279162154762f1855f0e221c5c37c869916ea2dcc7c585e3164a18ac8b74c5f8a765474000855f0e2e1a6438886f906b245b47928281264a0ca42b58c5eaadf2df41948baaaac3316c1398bc4aa9b0a0413b8ba8aa3b00042af87170a761a6438886f906b245b47c59325295a0c7ca63c56b16ed52b62b58b54a8db099c2ef53258ad6019a910c07b0e81487e53c827b15014826317862d16ed47fe1928a7aa2ab06dc0e180f8a1672ca458c831914f53c5e1c98f889e2b054c3ad4e8380ae0e323c7c607020e0a62000cf150f1e3c5c128824f048a14f429d8213043e3a0c1e480009d073e1c1cc8e588003178c285851d076e3a0c0008edb2392470c8dd90a70da6160c04285ab0476212412c8eed8f16554a000c5e30a1614741cc8eed1dbe3b9ca368e910892160c04285ab0476212442882590f161fc4000885c9e2f3c543c787110a7a14ec10f86f921660934792906507923c5a832cfa31e4f0e647334f259e4a0ca41968ab29e4b30441938afe9e2f14f410f90b304821c4429d86f903ea084c140828304ee419478b921f244e1b5c8aa89af17e603d41ad4f178a1a142c28e8399298e3cb474e8f250892021411d85dd1e4e1e4c3c887f110aa4ac473e83930ad63c0c78f8631264a181478b4f279c5a011c0278e3f1e051e3e3c78f270bc63e2e388853b0df24822793cf271f161e3a839c4030bbd3e2e28585090e2214f429d8213043e1be491083b31f1641cc7d18efb23fe036c013807b01461d443c5955304b20e5c2ef83ef23f13e2e1d98f8b073252b47338f0b005e01ecaa687f32a3a1d645ba8b250656029aaa6c51d27f254ee21d8142aa3b1fa43f9878b0eb2028c13e8e2d008e013c78192c587de38fa910c50b0a120f641f585df04b241949108fa3243e489c0cd86d7151d48862a383990a1a1474a568e67298e3cb47928b2908920ab49fc8ec30fd230cc3c582bd03fd3c9e3c7871107920f1437e92c50bc62dd436a86d90a76087c91083991e4d4b1638883c90dfa1e3c29d821f007a0f141e492c50732531c7968b2905620ab473e80071d854b1690f92270dae2ca48aac2b1055a40940039154a0cb41cc7c5c3991d151e3e3c792c50bc61c4429e853b0426087c37c8b2516ea41941d98e830a8e3e2c72c8eed1db63b7c3178f95805e558a7c5c50b0a1201247c580db1302549420182590bbd3e2e7c38f951f1600ac31795629d07418c1cc8e82a0cb178c285850907b24194a3683eb0a8e01242ef82592a4a036ca8cc3991f0d4b1629e951ca16754648e3478f8e220f241e283b70dfa54742f18b750a16))) (q (ReplayFast.packedGroup 6 0x2c4cae2d3252b1d570e10f853b060e0b6c8ae8b2d02a2503c44181d51502570609695bfa72e13f2a07c3070e22025419d8a810dee075c09684cf281d56f638880f506762a0437b812d273e40caaddcb1b22ba2822adcc379091956de7df95b5941e0a1449d4fbf80d245744bb4f6f826605ba619c32f054d2dc67df8f3d055e3dba439c3f300020c1c2f18873143214ec2f185310e2e1a645b98b2516e21cb46198a8aab67196433d4b7180c248b40fc85e314322dc45a992f518be07544c0872d1516036c09684fd106620c43b992fd2b2f05bc0d7819c96e31c4439781e1069e1f7c3f187c30f9221bc41b94b7166e2dc43158b750dee37f626784f896e30ad414894a7256a2d9a439c3f30bc614ec29e80010426087c6fe835505ba0b5c5b98a19166e565c06a8883023a178c592871116e2178c285839910e5565e2f18a19166e04742f1898100d22862a0bc1e90bcd37f61f985e300022d4c18385e322ba2862439d0750a8e0124a92825904b631dc85f43f38a6200041f991b3060e21cc5928dfd16e60b74924ca1916a645760f085e69bfb14c429d925d0e222dc6316862b16c24f045ba48738a62087c79482131002142c284887316e20d5444195ab0a16142438f871d01da0e5491b83ef071a177c00c805b20f24b1c05e4b7190e607d410f82130a760c1c287850b0a121c442e287172492455407d8883037206ec5b8833b06621bdc8ae958f05be177c16a829b07d60fbc17780931bf94576298821f1e5214ec92e88010a1a142438b869705b64e7c8ae524990e614c410f8f29042607d429d925d1002142c2849417264a177c2019248a64b142c3888717264a565aa0bc2db060e143428485c5249203d40768b7122ca457682682af22ba0e54152923700360fbc1c651658e3e1c749454b71963628243998b7090e714c410f8f2903ea14ec92e83070a1a1c444398fbd01b625c48b282dd130618b4315897b1e7e26128b2c9770e66171449d8b7183c20d3c8b287e090e749742e28b7106aa0b7416b927b209a168c395942722ba0abca0b916510e5509e7e382a4a82f029458b45a38b46019a976c971050a2c6a5b8d58d0bba101c924440f92f60a145a643f38a7a0fcca0b8b7087e70fcc29d8001060e1c4410f840f284e220c0ea81eb16a60cec37b87350fce133c9764883910656960e480f8a84f00041f9840f043e084c59295a505ba0b5c5b98a19166e0544a1355aba5f203fca57c0c70bbd509e29e850b0a1252bca1385df07de528c8fcc397073247e2a13c50b20f2355c1979426ab4b00041f994d6ab2f031483c80ff1aae0bbc0dc959aa9af2d4c50c94b183c252c29b4d36925d61f9aa58c3070bcf1cd4acb440f8bce2dcc10f8b250a7614f4388840f0c5618b45ba8f3f16c1509ead5862b16e9179e2f382dd16a5179e4c082791622177420394b087e70fcc2f35417a2fe466c1c994d723154e8e388932586760f2437b4c5f83d64bd22f3c5310a761c5c34c85e716e201842b58067151a286c619c12d27892dc629e8b49a2fe0e6476b48f39dae036c7c148f196aa1586142898287e700042858509043e317c1aa94170ac24b6c07d80f907e6177a2b0c2d705ba0d5410f8b710ac215ac31146758d5e4e8a311d4571305158629d853d0bba103c99285a30cea18b4311862b0ac22614275897a8ac315842f385c511e223cc2758a1291e713ac8328b3101b60472478c50d0a3a23cc4788b5d167628745a480b9068205440ef82e1151e04b40b7876f100a1d2442083e502fa161c358c6b1107d168e1a683071306286c59c85a302a20cbc5468c33168d2dc616b82dd06aa0d3410f853b0a7a0c1c6aa85a316e23b0c207862b1ee32c5413e89849d872c0c13e897096e30c1c1a6853b1aaa168c29e87110b8a177420794270c5626145ae8b3b143a02e41a0815103be2a3c096816f0ede20143a483e502ee05f41cf84cb16e12d2659d82a316920a4c76180db1ee1168e2d18b76a84f509c59454178002317c16e8355069a087c2858509282e5694ad885df018e0f2407f55b187924be2ad2c2dd06aa07d410f82130a76142c2848d552b5656942ef95af818e100c07f55a586aa14ec29e850f0a1a142c38f87110e3a41e406292f91aae021417a81d3251649a41db84b30996120c2189039298f2c7c5b2862b16c5505e18394170a763554a6394278ad6168a7e3c01d015d317e000821f042614ec29e8717284e317c7e394ad2b1f41e406280f905be06e4ace82d49f8f1c442078fc7050a25c44c1862b0c5a3e2c79f897a9f8f1c4458d8b550c5618b47c58b4d1e7f13ac37b4c5f843e084c2f385310a7614f418387110e2e0b6c34b8c5f1e7e0cec37b939f2b4a09ec58d8b2d141e2a040a8812d2b1e1d6a79fc0d50bce0c1c3888259018a03e40ea833b0dee4e7cacb85e716360a1c5968a0f15021ebc0a8812d0eb61e2caa98fc698bf14ec29887170d2e179c29e85090e2256342ee840f18be3e2c37b8f3f12ee24ec0f095969e7f0a1458d8a0f273e2a040968e7d01b63cfaa56d5af04f652b2ad7c56b162556ae29d853d081d569653c8a07160604b4ad1ce7d2b1f0e64812558dab1a09f413d8976ab1b2c24142896ea84f0004a0b853b1aaa0ceaa0bc3c929613e2e5ab828513093cb608c843898bf317c25584070712384a62fcc5f050a) (q (ReplayFast.packedGroup 6 0x13e44b48831025a4ff27dfc2751f7e573e5e28b91145e4ed6396884a9f7f38ec7094f8b8cb2054439695ce9c7738ec7c58fbe8eeb1dd4a0985c504fe09d462d8ba70e5a384c2ee94cf06ee311c41780b927691dd616d8775282727448ae894e8eeb09fc13a8a5918362e9c0f3806927ba17747898775188e09449359412abab4f044a455cf89fa20ccae5c7730f9221bcae54fbf8bba1c7c38e8391260a00647df55cba56605bc157867aab57178c9035035800207fc0fa82130a6214ec29e90352b560d5416b95cb0a1a4e8c44180ed1d12142c28490732746220c07691650a1e142c284871f0e3a41e46ab82f50466074ca078e3b2b9e456c8f985e31e023beaae9c12d1b91573e033856b2b9d572e298853d0a12572aae8c2932565573e8f98f1cab9709dc14195cf133224f4ae58988ab9f17742038e1307123e2c71dc5dd1c753e2e2ee871f0e3a125c71f8019019a3e2aae6c99d127e019cae5c65903c656ee39895b78ad642caad5d035000207fc13b8283050214c429d83070e2256ecae2954d16fa15acad58bab0dee133c512872b0e2213d441987c32b6e4f045d055c5842614ec38b95c4ab7726844c689d30bba15acad589d513a615ac38884072482524e9e084b4a06b00040ff81f504260a04298853b0a7a0b7416d9035146e0c1c388873113f20cec0ee86f709fa20c49e084e925fa294ca498a56a06b142400081ff05020a0c13b90352b75388e8118e23209d40d681a8b7d171a1cc40f1815109fa20cc3b9816f2b8704b454b50358e2e1a5c183850f0e3e1c4438e80c520f20cec19886f705ea08cc9e084af24d2074c0ea84cf1ba613dc55dc83310621dcc97e816f035e05440d08abaa06740d42f19032ab771c5c34b89a1131a26c44a285dd02a256ea15dc62f057556ee203873103c613f4709883307121dcc255816f0266272aadbc1330c5a0aeaad7c4071c2556ae2d4862b24b9535e1bc8b66a9631cb4a4ec1e309f9509e008949ca4f700ec93d540f896602b493453a38a161424ad552c784fa01a45034fbf80b63e2e05e92c704d538ee71f83890032033471d80bd05ea09aa784c2010f660a1a5aec3ef00ba0e32439c93b04fa281a42ccb0504fa25ca3fcca0f04f6281a366cb5504f62c4a2f2c7f909f9168e395885887d70bd404680bc83ff1c5c29d853110e607fc1f58b250b461a645b98a19151604b48da91a71ffe18ac9cf8d5516e9168e16e8b7305ae2cdc50c840f8cb2078c1f9c72d21650fae0ff94d7000107fe43983f30a6214ec29e87170bca07fc34c840f18be07d42d186cd07d61c44a0791b487d717148da917d233218b43158f091f0234ec3f6884d27c646441f583b31aaa26144048b5c9e1349ec1e48fff1aaa04b454746cd9d86177420391988b4717944c1806714362a340968fff24f63e0406d93c4881f07fc1f988730a6214ec29e8001081e03542d186cd14123c2438891b522fa46647c0862d1f151b3606a87110d9a46d48be91990c5a3c247c08f8b805e34ec3f987592ab2464419d83b30ded3c269d191988d9b0c1c8ae8b1a8b4714c429d87170d32286c38b869929622d52207c5310a761c5c34c871111e24bb420791b483ff0fcc43985310a760004286821f03ea3e2c1aa82dd05ae07fc44185a31e563c4407691651cf61b347448ec1055e563c5044e898e3e1c7415282a305e2045c0e946cd80ce286c0968a8c8b470d5410f82dd03ea084c298853b0d9a28242d188828d9b0d5410f82d705ba07d410985e50a6214ec29e8e890d9a220c298853b0b47142c28485a28d9b2c5c32c83411106142c948867f10d61b342ee80c7160631dc07f825b07de42ec1ca90c08d9b142c28485c50bbe41e46ab8841065e2ca4ad886c90d9a496a744c355110614c429d850b0a12019c2d1d5af0bbe143c285871f0e3a031483c91651aae021417782f522b6074c93484b283ff0b5c16e835503ea087c10985310a7614f438885a31f7e3cac74481ff281e28220ffcef91e221434285851d0a12563c316862b284e399469d87e90fda1e2c42693e30b623c2428183eb0bbe096408e81fea84f49eca138e7b055e3b02ac7c11d162d3efe1aa82dd05ae168c2f28fbf1276282c06e86592165503e316862b14264f0450e4fbf86aa0b7416b85a30bca3efc43a8837281e13f2a15c0db12a9503e06e81d712a9456e92b9043055e456a7dfc67f0cb201a44b94f8b80020fcc439821f042614c429d83071f7e3c447c5940f0ce6570ca15827b2b1e4c948ae8a06ab1f142c28487172b1e41caa15cf2b0c5618b43888b4d27822d5aa07c5e5060e56ea7c5d40f1e21103e316862b081e4f047c5540fa85656327dfc00107e6087c109853b0e2e56dc3398fbf281e283c13d95c5140d56f60f490b2a81f3efc000853b07e621cc109821f2b6e19ccae185e50a6214f4183915d0ce6142c2848717281e56f4ac780fb0bbe0fbc8f955bd860e1c4404a833b15021bdc0eb812d099e069c97e883109f5503e16f850b0a121c4438b940f2b1e03ec2ef83ef096a12cc19d952708aa1bdaa07c2df0a16142438f8717264a56f4a0785df0662052c16a82f11c053efe0008fbf2b69571e042826a9f7f0c1c7df55c38e2e4bb458d827b2b8a2c0aadbc21f0426179429d83072b6e56eeadd95c72b86283cae4c307282d571e38b8b5504f6) (ReplayFast.packedGroup 6 0x593638b82dd0d31188e311964b84ee0a0c4cc485990b209dc1418988ac271c7c38e8b93018a0facb095649930650e459c4a03825a280ab23d64714b1201e40383e6ac8f09fc4a75645817257eab21c40b091559060a9962d25a74b4c0b9563f89be0c949b4563d83c65472b1dcce92b194e8e0a193a2ac2b057421b560dac1a5852b16c1532c5922060d78880ac73070416a563782a24aca9e8c1dd062e4f42b1ac4cb098a060c9a256338ad607a4a8e56318636505ab17c72d2c4958a6b148c1a95a705440968ad2ac5b0de4b15c657091958a65238ac52c4f0c848ae562583c61f32b11c73109f92b4e0eb8ad302dd4b8e9718636ac4315aca8e561f962e0c7453e561b941e078cb0d561d863a505ab0dca0f165a2d5439887cc9e0347cc78052918ad64a42b0ccce92b1a2604abcd57916a5583e1938adc800314dc000560dac1a583ab0bca0f140e09ec50c4c199832585613b82811449306652c8273145d2f369e2875b029605440a98bcd183204cc25384ab182d584e0e9814b2c1158462b58c54ac1f078c2e2951cac1b0a0413b856b17515476398951d09f91d963b2816eac171cd43ad56098e621d6ab03c4b5083e12cab02c189030210dab01c0790a0608ba777c16305a53a16777955d1d093eae1ca8faaa5231cac94854c59cce53147de55d99f7a57647d1560196960a144bc55fd850a2d2cafe8b4eabff0a4c4ba55fd86f2356291bc33906b13ca67949223072a48da85ed0c91d3a0e6485e55fb83ce13f493680e0aabb1524aae55f7860e0c02af9d1751d9e0e548c155e1965a0a144b9477d82361df2919c6450d2d1e060be878128fd069e78f9219072a48ca0d2d073099505d60d281a9034d05c60ba81ab02e1392e72583d8abb30e4c7d555a3826e4dd2aafc1d909be4b6427088331062036ca41c77325fa520a0d0c1af034152be254840908a15036ad1904ca757137c96c93ab28191dee3e492b289c3137c96c92ff034d07fe393877a82b70e34066826a800307fc27095e102b60002989c4cd09d9056e62f850b02b657a4afb92b7080e177411d415b98be5232000d5e109c207fc000815b0a7a14ec2988037042a557c036931301de03dc38b869900c20c1c28595e9295e08e417782cf2bb24c94a0b95f2abb30a0413b954d171a047451254afabd21c5c34c871f0e3a0fac0e987390a1e1c4425a84b327825762989d5fb0a16142498994aeabf757a438b86990a161c440dc833b0dee57ec2ee823b01220f5aafdc509071a1ce4afcc4b509661154254555f842a00dc67495f72abe01c2afbcf7b04a2466a0add5e109c2056c00055ed85020a0c4e54fbf85020a0c4e9415b8066143c28585090a7614c410a948d00da03cc07580f12bda177c0ad808306623a260c0865282b7143c284871f0e3a074c744816302b60e3c04383f89d13142c63b850d0e223a247df55ed81d603c401987170d32143c38f871d07d641e40e9808524d212cc39c55e189c207fcaf095ecabeb2f1413a89eaabd357a47c18243214557ce62d8a592be33e2c60d55ef9f0a09448db55ed8a6214f45a4cb4904a257ae72b8f8107323dd2af4c251048a3d12af3c12d056557964ab893d025a261aaf1c067135233544ac55e189c207fc29895e099d333a4140828304ee2632af0c53d245a142caf08c772bb5578613395daabbf466c2f19198abbb2b7466a8c56abb72d2412290a11d1e0e6484b4b49969246ca270c21f09c11ece71687b3051952bea5780fcabb349a41198332abaf2f1c13a89ecaabf1c7c38e85dd07d6557c99d55d3810602baa46d2b72919573e0c28338ab8f014c25455c589d21bdaad8c18906094a7e32c929f27b9503e06495c68f7b0d3c3de867ea7fb505c62653a38c5a04cc8234f219e42495c1cc921a925f18ac497516584fe311c62d81e701721cb41f3947309f93c0678e8f011de90fae0e183eb04d53cae7828f2b07263bf2839c189067140d64a78275145d38ee4d58275170931ee02d8497071d1df617882a68eeb2fbc2f3c27f1355138681a80010a6214ec29e81ff0a16142410981f50eea1df42f3835505ba1384839488383c613dc419877302de04b457e8f8b1589138644180ed22ca0c1c287850d0a16142438f87110e3a41e471d8d57010a56c41db832f05ea132c0e9814b281e49a4241843109064e8c63d8a0114ea13845334c7ba7fa2bf463d8c7f2ba631d29fed1f329454e8e6088067147a300460486290d4e50022f3c77d000207fc29e8531206a084c3ba850b0a12179c8394fbf860a0cc22f3c53d0a7614c41098775060e1c44ae2833b05b64f0437b84cf0792220c0ea85e68efb00040ff853d0a6240d410987750efa0d549d1477d800207fc29e853b0a6240d4109877501f60c1c28585090e223efc2ef8c77018e03fc0ea81b706760cc437b8305099e4c94148850b0a12177c04a871104364f043be827327f91df656e8dd3034e0acc3e1877ca7fb2e9c5508bc10e6a4f52992cbef04e62e127dfc0fb060e1c44062932501fe0b6c19d81d50dee4f0426785e79576179c52c4abb89ee179c6e98aba8eeb1dd420385dd19d20b5c16e8fbf135627ac4a789b91f17078c7c54fbf84ea573a674cce913a209cc4cb4775860e142c284877506aa0b5c16e8fbf135627ac4a78e130e5a078c71d85df07ea0f4c1eb84cf012a))))) (q (q (q (ReplayFast.packedGroup 6 0x174c13f827503be520c54b494b824e079c00085d305d6224c2bb87110e2e16f44a581312782253413c8b551313190434c86f70df20b6c2678307157525365848b0d0e6a04cca6d494b800215dc2e885d30b8a1b1c393894b04f202dc5a58b5500d2533c419882f0ee620141f3837706f22d3c38b8171179a04cc16d92f12a4e2d3422c869892972c24abe915c824f0bac00085d10ba61c442e281272782252c13f827517422894099872d29b5252e33984b51126079c4568739105e0b7c402894b169609e4585494b81720f9c1bb92f1129609e44a38b0e92972d3c4a3c0692c81049e2e885d30b8a049c13f8275144a22563af8a96824f049c098cb1504f22d5a093c8930e4604c48ae8b0911c2238c5a588092cca01a405b81269127281c13c8a0e82631c8c18f832b141e2c2447088e3169601a405b8809024f57ec03d80692cf2211c0988127029e2006a6080a686e754bc33d42eb93120bac00085d10b8a1c5c2de8373127e268cb2281e3017e019c4568833105e2074402962d287a0f9c4d3839f06ee20041ac92f5060e06e425384a9096a57e420f845714e2578a400c1e3115a20cc437872d05ae267428ec11d072e02921b9c0010ba20bac4c48373128e02fcb22893912a2147439687110b8a1c5c0ee84fd106620bc437880507ce0ddc1bc894b10024bd40dc84a7095212d420f93c1129a518c4a9480185ae19ec32c89408a3b1c44315862d2baa254a1b9c0010bc217442bb82eb131214741b985d311260d64400850b0e224f04b40832f140612d40a18239138a08ac7e8480185d600042bb89890bc2174428e837311264bd40ea8359060e1714b22896b13ae27bc09680bf1002520a449c71105ba0b5c4b581e3137604b40a8968509be13744f793c113b90dce2bb85bd0ba21c5c44982d702be0d6497a8e3f03720b4c16886730e7212cc25a952706e6222c17782152bb5224e33987110b8a1c5c0f188ad1f1620cc41789b312b61dcc40e8805017e0c9c096962d07ce59e40b789b706ee20040a584a7292626f228ec97912e21474b4489828a3b24ec0f180bf1126225428e87110b8a19cc4568f8b105e20c44b9880510ca0b5ca1e83e70e720dec25a895527824b244c249898002174c17585d12c8a261c4cc898f127a078c4568833103a58b44c987c30e2e3e2c4c482d702c60b441ac8291060e579c4ab48ab825a59d23afc72d2ccd0bae4558275000217442e985c505d6287c51381e72c8a02e4518872d09fa20bc40283e70ebe1e54afd809d13e51e561ca83970f291d7e388862b0c5a28cc9e08a288ebb077c04e812d0ebd0bae0ef80010aee16f445582750ba2174c388806905d65914551806728c20c9c04e812d176203849e0875d2bd22ee2b22c0010aee5a225d8c1df064e0274096948317622f2405c964d01c219143ae8bbb2bd34bf426e817485d701a413a87110e5a57a417593c5278204b40998a9aabd31cb45488b7f013a5912175c72d00d2047413a8717278a1d6c09681b302962a9454995fb06520bac16b82d1012a2a541ac82ef2bd152be3b187d6915b1cb427e48ab80021744a578a092cee02dc2bb85e111565a2450d48ab93e228442e287170e5a2024a678833105e20c440b880510ca0f9c1bb837b06f22854b4588ad1156147438893c125922872b45c673142612d426e862d026e114420484a0a59352f426f832b265e160c35192c8a95f59dc05b8001295e5a2aac7d58f00cd5a2e2bb85d12d12019c2de8b1d00d2171438b86730e5a0474a6795fb10122c5c4198095073e0b5c0af881d25ea38fcb1681b916424bc425484b52bf2115c1ec56878e4e212aa57d677000201a40ef80b70aee174438885bd2d0e52bcb4593c118b25a04546968d06b20c1c197969196c62d1c26e817b2d1f4dc427b568d85ba05c45b1877309ba20cc27b568b96ee5a2629d964ca95f01a40ef85c50e2e1c9ca4194cf15062a34419882f2c9a0b74a65869d102e20143108645037212bc1f38c59150a0ddc26d94aead0f01a405b85c50e2e19cc396811d2946533ca6d95fb029620bc62c812d012a20141b98a8314fa50f41f382d7073e0ddc39c95f907b15a169cb84f6910313740ef872d1102036c0b356778002174c5038b0300d2174cb3b8a78ad073e2c58256818c825932440c12d0e5a2204adf567f8a621802b3ed0c5073242dab3dc16305a9200639384df09c2467c1288395072e2002175c6a900d2077c393875b299e06bc41788350f9e49ac175824301c159e639693c4acef075c0968711290605c458a8773278220cc58684dd09ed520e096832b25b2137c4199483106159d619584e0ace716f40004ab583ae1c8c26f8ab50dc152f6396862b2979168e2d18a20ace30c9cb3854bd89be4b6419594bca81f503c05e56718c564eaab37d6712cde2acab38c12d025e3002b37c13315d53166b368c5914f559b6096812f163d59ae59b811d16e559a63968f8b158a599e193966583c613f441892fd025a56fc9e281af01b60672932c34124c94dce9b984faacc757d45b956619d8609dc1418986acbf0b6434c565dac4a2c5ab2dcf8b157d59667c58b309a6b4bfc69a56578e624f12b2acb690e623c52ae8c9b913860544ae8565380f6551236dc6db0e0e19eab28c96904ea2a822d1c56b0b45397e72f8fb107323e62b27c12d02dd) (ReplayFast.packedGroup 6 0x1c5c10282db20f20b4c41c82cf02960a746ab80f900c21d6a176c82f100a1f3c419881d16962cb410282db11e241e416982cf169e08a40a58291053a4f34adc8b3d03621c1c1764017802e07da143c1050e62175c2ed85dd00021c5c14381e92c4620cc3fb886f0f1a20044708a1a90035a8450580bd06fa284450d8061142a15ac9df478d850e07a4b11883310de1cc43c6880102a256fc47095e900cd23862b580a48f1b00042ee85db0bae1cc4082828703d2588c419881d10de1e3438b80bd06fa0184b2a81e92c4620cc43787310e2217142b5963322ba4a8433e859f060e188436a86f916d520060f49623106621bc38885c51672505c2b59633060e19f42cf86210daa59223c6c8e72d3e146cb16856b014a0db41b488eb2a4e237a143c1ab141e000408281ab11ca4ce45aa85dd1696176c06a82590bae1c5c0f188ad10662074437962d169e0a1c1bec205017a058c74182d51e12549a082c1ab2b6a04140d5915d25da0a144a5410583561774b0087310b8a1c5c47088e312ee079c05c94cf101220cc41788350ee6201493595fd1ab20df43c695b500d2038403d88f12bc20d040a8874902da0414a68802d100123c610282db1ddd1e360d585dd2c0225dc39894cf105e20146ac83772bfa00042ed85d3080e15f4478856b248256d40d588f1000201a425a811d2d3257822a0c12d063a150219ec4250c3d0b9610282d520f20a746ab40bd818a081498d81f701f2004c0dc80bd053a0b52094c65902a2078419e8833105e20ec3b987c910de21043f2816f02e60b0c16080a5069e04cc094804905ca38b43c68298ad4f081416d8226ac931be459d561b91ca146a776c42102c31294250816107190a1e3988287165a586c3d7811d1dda02929eacb4f150e58745905231a63603ea784c36d0c3a146a0d5c80d0ba6175c2ed85dd000217140d594cd29960b7420381d503720d64b5383071e12284450596a1127627c405c9231100e2852918c7310b8a1c5c254842b0c22285c34c84fd10124f542af8833073e025406d951d0fee167c1ce836f07ad3c26a6581d5299a1cc427e8833103a3c24918897912e6506c4be5231a94a50ca784d4cb05ba06e438b84a70956050c62c8ff68357174c2ed85dd000215f40d5838909663c245088a1b142a15ac9184f0989662034a528731108e5824b55806123e64be41e292da8357174c2ed80010e6220341a685d70bba096438885c50e2e5abcb248a111436282c2b58659014a42cc43a886b035a06ac0f387db0f8a0f9c161837d06f63c22b57d2f503725a9c25484a706da12d4210851aac93078c39884fd106621bc2be880d2c925aac0f5835b2d5e0544b0480612d634c6c96d56af91be2ce458b851b0ad610bc33e86210c5a18ac5988b3b08420cbcb56c2a10c3d5aae4c189731f1625c2b24c0d500d2101cb24856b043e3c420acc7110b8a2844505893b142a0d040ac865903ce02e427e8809106620bc1cf881d10821d2424584bd02ee1024b54c4cd142d203616b880d040a20e2b53c38d2d4b00440fb56a3ac4a2fc608e8bf101495a86457851aad3f23bc28d48e791ce146ab4ec8e90a351a0632b8731216619fc0d688750fb64f3232ec65d02b21c4438b881d0f921a029cbc1e3025e4e5c9af55f7836e2a2c9bc84dd168a4da414e95f6ad37054c64994a7088e56fab4cd52706da108499c5697884212d2b4ac63d0d2d5a4e62c8a09142604dc4f8468189164f2c20482910c3d19f634087030cf9225e44b851aad1f13ac6aa568d86ee467aa31d46317555a2e4c1827916255a262de964489eb18ac39684f4ad0313a42654d2d906618b4696556faade266c964898caadf1cb413f956f17562a5c31594cf09be4cbab3fc7c5256513d627a932f906620c443788650cf61c1c9974d359a6a13dab3cd073099959de0ee84dd2d1d59ce20484ccac2b129cb0a84a0accf022411d5645880a1802b20d24124020e4c91455e3abc657a60968a8d19073e2c53e4c29990630a47c58c0c95932c045648f8b156d578e0f1968509ee06bc0a888312a5e29f25cacbc917123e2c5ca55db826604bc54855d583c655f60a89684aa5f4bf469f54c1817e201e0ac88069a5b196469654938c5218ac51d5463975218a45d0541d8c5e019a964c323282d48ce5be8869864621a2838c32322b91b6e31586da900f0de432e880685d712cc17584b4979b0c7c9b44bb19c2241c255dc7270eb529c63528a0383f61da24e4d19923060e4c8ba49b794121e5618f9416824f115c2544001ace60004b3f8127080a0002175c41f2a4d049e00085d305d6049c3ca89a112e209cc4c3498f83c65074314870728011e5609382eb0002263c2e989b30aee17442de8794936724f413989448f2b1e544c4c31b22b91e560f187110b8a1c5c4e4898d017e26cc4ea93c113961e544c489d28f2b04cc0f188ad0c5a59e441788050f2a0f9a4d9c1e30b8a1c9c27e882f100a0f9c1bc89cd1366274c50189b71395280e38b84ab246526de0f1872709fa20cc40b813309b618bc9e2839508a526ce0f1862b0f2a520c4af498f92ee24ec4a6d15d12970c744aa412785d600042e98127129609fc13a8b7c929700042e982eb2a6e049e17580010ba6049c4a5827f04ea2ea42e9827f04ea28940ef85770e221c5c2de894d17564f044c4494d80d2)) (q (ReplayFast.packedGroup 6 0xb3c0f5835b060e1cac09681a1099e078c38885c5279a1bdab2ac72b1071159eb24872b060e0ce41708567167620e4594564994fa3e2c53d456783c61cacaf084df162e2c0c46c88db09f206841a081510cb220cc41781250f9221bc42082c3058219fc35186a503f6159c3b453a3859e07ac1ad83072c922d8c546873127455926395880103c659245428a7d161629eab24c2cf03d60d6c395830708ba5806b2c8b1e9617054432c88e090e709ec5854801820a58043668873100157f62e293cc90e7041490f81d72bfa18843958872ac674d8433e55fd820a1cac90f81d70e0a57849b8812d0b8a58b418395fcac5b1c44b04c4eb0df5578619595e0ac03119416755fd8342133c9e68d548343075c27c883310621dcc97e81a102dd578626f862b265f4cbc27c53cd8b3e5882587cb0f04f62d3a9b8cb5704f62c529a1cb3d04f62c1a963c54b0af92006167810508ca1b3440087cc9ee31c7c38e87110ab204140008f7104f623949a18b569ee31c7c38e87110ab2235c9a18b149003078c39884fd106621bc382862d100125e613d8a7890e713f4419886f100315ac33e47cd961a09ec5a64705963609ec581446585ae317a22ec1e32cda4e5c26e935f035e4dc2167c5e1020a1c442e287172c7621cc38294cb05ba07540dc835910020c1c39884fd106620c441a877325fa216c16795fd02a6119442c82d108ba184c14e964d067259842af812d0bd205b42cf92c70dee25d4267937688cb04144398731100220e4b30445d820a1784b1d8873059e57f40a987052996075416e873109fa20bc40288330ee620040dc80010e3e1c4438e871705a615643e685d52cc204b40b692c712de25e405f93cc859f04142f0963b10e61c1416782dd299620040dc871709561a6c25294dd08ca11747b8966109be04b48204705820a21cc31187052c0125fe977897e8e0b04142f0963b10e61c14311872b05ae5782382c1050c4621cc3829601a7aa2162382c1050c461c1416784210a26178428b85df2c76000416b95270afa0fbc2b59198abfb2c3c13e897c8e0b0414311872b0bc258ec43993d510b20b5c38295e186b20c1c400966103c65994096897d2b83054cadf53d59f1659826bac5d91ae91c1608285e12c76000438f87110e3a1c5c16b8eef0ab21f342ea858b0afa101caef42cf820a1784b1d8873059e1c1416e8359060e1cc440093a389ba2856097935f10624bf469f81af272d251e14e82d0900329e413e89548f9b225c28d827d11ad1c160828623059e1784b1d88730e2e1c14400885905ae1f3497a84b103720b4430993a32cc1200643981e30e56251a3e6c16305ae0b4430e84b525551c16082887303c60b3c311872b0f9a1c14a52880110b11c1608285e12c7621cc000871705ae4bd41ac81b90e0a0b423e6c1050c460b3c39581e30f9a21644a3c1511003196447096608f9b04142f0963b00021c5c0b182d705a20d64382c3070c460b3c2f0963b131e3dc461981132cc2193c62c862d20050b3e586827d12f5041600082590bba176c2e9810511da4ce438280d505161ebc3c588010f9a252c5b38a190ba653345a981e10bba2d6439a84fd10662074167941b166d1f362e98a190ba62dcc39688ed2672078c3e68b67128e2cdc50a88331159251e0f185d32b811f360f185d316e61cb447693390bba175c2ed82590e2e1f32400c1050e0a20042e98a190ba653345a9873516c24f545b38153128d4f562e98b610e2e23c450c8b3702a253345a98a19277f1cd44a3d397151520062e98105100228642e98b7316c22d9c0a986570ba6078c39693d49003174c0828a190ba6041412c870501aa0a2c3d7878b000223b499c85d70bb6177438b8b7304b2078c39687cd86fa2cdc3e6811d0cb2554c85947058ba6041400088010e0a2862488c1df128d1c162e9898103be23b499c85dd16b2176c2e293bf12962d9c246c15301720de438283e7091a2014381891092971c5c4a553bf8ba626040ef88ed26722dcc39688ad10664efc5b395c1142a2cdaae0c153115a20cc4378773101a2d4c592915d02de0ac469953bf8bba174c5ac8981017217140ef8b73115a20bc40283e706ee5a649df53d591c22c92400c5d3020a28649ea81050ba617745ac85db10022d9c1bc8407071248a29eac1050ba6286425788018002041440085d313022d8438b88f1166e04142e993d5164956e626e812f09ee529e9ca816ca7ab05440f381332d0a137454548018ba62d844769339096a28642e9898116e6079c39684fd106621bc38b88012d362d9a400c98110024efe034966a8857058c2159526a5430cac5404eeda08a178c821454183c2150250ac86f0cba1884a5348dd91ba146a470c1330c5a0dca400c20502c64aac215c61d05a906ae03781f6820b06ac08282ed941e27c4b0e8a08850f1c442e281b102ee05f41f28a17073e10ac2664105850e04140d585d70bb61774000871703c6588c4198773103a0bb40a8880111c237d450a8c5927aa18f432e4a158bba176c38b8c59129712ac77648e98e2e3164255969491c300040d58105050e0bb44708a8091c70184b0448e18e622c6c41cc15103c65702400c15111ce146ca0d836d06d2239447584a1095637d4474812f11810bb60f196230e62177438b801726720bb4167878dac3e505a167c0c50bae) (q (ReplayFast.packedGroup 6 0x4da40a984cf09aa13745b38b6d16de2d82792c71116a6239458d8a810b9a4d940968f25034213745b48b4c9e4b0c1c18982ff16792fc60a88540968f05645a38b2916ae58745474b4783c62d1cb1f8a7b063e457217fc29d05fe52441804b478e5a2c6caf08a8088bb061411d415982b2059c00081eb06b60c1c22e8a19115e286c9b28b47065e28244f88a0d02f6568c5098b698c7e2d6e3888bf0968f117450e8a1b14120b3c4f8445d82b207ac1ad8167020a11745898b73068617440f18b5b017e2da459c81511e4a2ddc1978067151a2d1c096817b0ec93c9622e815903d60d6c1838067151a34b6393812d09be068246fc1c901fd11760ac8b6908b9147646f936488bb059c0f5835b1a5a1744183834d01aa0414000828f0f5e1ed4407885308ba14747c588df26ca3e2c21d872d03c657a4af18f2514fa56fc26f84d502a60534a5285af082e108420285bf247d14760f188ad105e2014419886f0e5a17145818b1d162e1474a114f259f16578c53e84df1675117639681e318b256fc0a88b3108ba29f2696cb371f162c92641c1c901f92fc62df8f3e90031c4438b829d10020b525b7c711083e549c2628553074e4bda5b4c46502b123d647a851a91035a5c25341a5880a03ea0acc10502b2224c0d28880961f25cc508c1e3115a4d8450841a5820a05644bf8105034a224e449893a92ff5a2c5aa4881910225da4a6d63f130922064a689708ff30c7422e4287969a1fe459641a5aa6e04140d2872d1e490696540827914f105660b3810500021c5c0ac8b1316e623bc4c18a1b016e17342e885cf26ca079c14392f506b206e41838a8d034a2d6c1a1815f05a20a44784829d168e05ec2b38b6902a605ac9ed87010fae0ba2143c2d7034b286c59c815100ce059c5b981e70b9a0414af48a8d050e2d1c0d28307065e557c5bb41a586b606dc0d24287862603620d2ca8d00ce286caf48b3902a21c44180830325ba08ec04884cd16de1354b424159910205640d28a09110205640d28971110205640d2816706b24bd40ea8b25037206dc000828712fe4d8445642878b9e17442e683070e2e0b441488f09050e1cb438885c5163a2c6440488ad073e20bc26687cf25ce2c8a508c72d2d4525fe3968b1717e25972143c29d11b90696143893b02ce28642e88a11020a281c05b85cf0b9a4bd44f88359060e06e40db81d50e5a000438885c50e2e202427e81a5073e20bc50e832f141a05ec5878a0b05a2516c78486af2d510a1e1ac830725ea06dc3968167000225fc2e685cf1906255444b812d050e0682641c16725ea07540db8359060e25fc2e785d10b9a06e439680010e22171438b81a519063c941978a8314fe20244568f8b073e20bc53e87cf05a20a4478492e7099a2a22641d665151d0696183872d0e22171436382cf1506202427a839f099e0694a59497f8e5a2604b328a8a850f133c26a897e82b322040ac8c830e5a0b5c58b884b12e105663968167020a00043888a191276281c45789f10ba2079c05b936505ae28440ac8421050e20bc96c84fb143a133c69642878686171438b880528460a1c1bb8749029612a2641d37105ae320a9b8c72d05ae5aac792c12d29b534b631f8b0b8b7e1bda50bcf8b1675220644092f506b207541838a171306286c5b18a8d09ba04bc27b969110620cbc97e806716ee05d406d9482942f22041ac830725ea06dc50b8a0914f61cb41ac830725ea075458f84dd025e4d7c9ba8833106206bc3b992fd02da3c940ba4a178e5a059c38885c51616286449d8a1313e2174409b84dd0c5a4d7c9ba8a11106605f44048817142e0e7cb3984509617050c62c84b51ff5220616b888100ce282458f8a7b162e1cb43fc488185ae22044c18a1b16c62a3459c81e7025a1374abe488185ae1cb444089f1150a29f4444c1e31615220639688811426282c696935e9103596444096aa8ff305449cb42cf8e4622220b3c10502ce0b3c3fc521fa58e089a167c105059e059ca6681eb06b60c1c2328a0b140e27c450d8a090e62077490f8a1d065e28340bd8b0f09f94d0e0e08148961f0a4c419882f0f921f3c587521f83ba1cc4af04b0fa9c6096c173488983ba5782439c8731695159e1c6952682cf059c082947b0e0a0414a3d921f03c61cc42b38717025a4d0c41c84fd111220cc16d877329ba12ac587815302dd4d0e082947b243e04b4398937109be0cac0d04167820a51ec90f81670f99196e0bd83130cb53dc60bb92a882cf1cc49af883125fa20cc40b84dd025e078c082947b0ace0b3c000871f0e221c7438b8167272e068403081af02a2054c183819f11122c3c04a82db256a3bbc8aa80fb0ab22d74a9384090c3a3c2422885950c420c0c7b88319268551ee2b394cd059d4f360f1813309b6569a9cad39509f14e8e0f195be9003070418246cd852605bca3d92b28acf041440085670d9a22240828f8b0e092226582827b1659159e4008567151a2ce403387311071159e9d188010acd21ae2c585c28acf1cac16781eb06b60c1c08285c503c659242b3832f279a2c5c5818b190682054432c811d02f6018444484cf2bfa3554310867b10ea21ac0da87c504ba0b0a9e6c2cf03d60d6c0f1872b060e178408287110e2e04b40d084cf09aa4f3431095312caa2cd4599841f099213140e0966b874e4bdc2a984a8a79b) (ReplayFast.packedGroup 6 0x42e992c70bba00e42e28717080e23a40ac88ed0eea3e2cb18962913a2311c102891122ca314c1bb842a91db00e42e2856b2c4209441228fb1218a23ae01e928e91d3174c01c88e9101a23ac4dc966917ad23ae7c5811d00d226aa474c5dd0ba6101c00092c700720a0c40681e3115a20cc437872d0b8a57347c586db137a15acb1092410cfa167c25a86212d1d239e473824f0482428a473d095048a45b2472cac51f162aca46ec7110df20f4437d48c1860e019c0f180390e222c0408285a928322bb457c84252cf122969cb81af11491b6e4188865106621bc19486da85cb031407f80fb03720b92452c12f26e9225e0f1812d2b7e4f140d78061033a025496d46db8b521b6a3bbc9b9025a0a1c4dc81510c4218ac4f6962d065e25a4ae8812d0eed1fe60a886592b951e56398883912d51e3626e81a08cbb000428ec0172671123600081f6857724b4140893685731cb414088b3124a078c0b3c8ad0cae56a20acc5d3007200040ac9339057200e42e98166857324dc14188a682cf059c48f88bf1f16243a0b3c283113e223c7c5889c82b3174c406933902b224ac13f88a482b30a0414188a0826304c4a938369267104c61b69338820b078c39384db09f220cc3e1832902660aea01cc00102b200e4098857b0b9e17442e681050b8a1c5c246869d0d3212ac31e864305725a84473816711ea078c3939466891b171408280390b9e17440ac81310002123416d82ed129618f46fe873503d214745ad873503d21e3432e93c28f1b2c843ca8b6a8a3b2cbc582946716650bb69a681f6826300040828159007212342bd85cf0b9a1c5c09882ed0d321474b508a0f0c7617564db8a1c8a3b17342e885cf05da15ec38b869d095e1fe424687e70a3a1e342ea47f98e2e057c95a81631c7e3c2425442ed891a0bb424682db0ba21f9c28e857b0b9e17543c68389095e5294b05806120ee47ca2eacb2d16361fe40a885d50c762d5a3c6c73503c615ec27e88330ee61e344748df48f1b05443c647f983c62cb458d815102661754b428b0b16ad14762e785cd2d42147446e81e302a204ccb4295bf09ba1cd454047e7969a2c7cb0e8a84826300040828159007212342bd871711261f9c0f187f9112e1a64a9c863b026604c439384db09f220ec3f294a129b625da44bc159020a0b6c44b815117e22cb244bc10502b254e409987f903c600e42ea81310c762c2cb4247f98072173c2e680010ff2586a246c57b0b9e17442e685c50e2e5334a6582dd2c9a075434e88c10c7a12acb50889711ce123415c48c185ba0d6418387170d3a532c0dc81b72c9a533425788e511825a72472c7170c76184419c84a9264e52ac1c648c1ad42225c28d93711181235e1498a0c8bab1c9c9e642b991d64d920b3c8d726c900e6082816702b2286401c94cd16a60ae439a88e4857353345a987351e7d00e60b382b9143223b4082815900021c5c4c0957900d20b741ac8a8b007217642ea851b0c7a1a6c2558b6702a62c9418381df025a520c06c8b75065e2d1201cc9811432532c0dc82dd00d22c442e2871716b2101c01c8b3729822d9c255869d1e1a129c2a58e828073101c5ac89811432532c0dc82dd00d21c7c388871d0e2e057c1698e3f0ab2177c97b858b179a5234038803907ad2f367868eff0956535a15cc1671432516ca3d8b5305722cdc0a893bf16c10ae60b3945b28f62d4c082815900020ae25aec55316b90ae616d8b61143207844768b110b8a1c5c39a82b916ce12bc34d869d0a96519c5ac85d50a3618ec5928bcd16e9519e1bc92af09f90ae616d8b6111da1c7c388871d0e2e3bbc95a855905721754063851b1e12184ca93869916ba0874afb80fe85731c7c38e87110e2e0b6c7778559256a057c71f85df25e2549c28b85950b16047c21b8b6103c21cd427e88330f860b6c15c868f282e1c4418386f92aca519a15cc2910e2e1a643108b2502660ae2a3dd4cd02b1516e0b38b611432056408289812af20b741ac8a8b060e4dc626e812f03be01a427b95b9106206bca9752afa8e6508a792c1db063a0d3a6fecb0916962d3ca608b2c96171c445854bf1960a09e44b94b0b899e2c2a5e6c4db179929c6096806691df144c28b85de82f319ec2908178915f2da49b247f98b9e17340828001112e4d9413c88d68fcf2d34586827912f504c6098898482f319640a883430e46075c3e28749108252dc959817914e10a1e0a8865906e505660b3800102b20a1c50c87e713e222bc9b287f916d228723f3ca1b14261cb44f8935f10761f945078a09063a1f9a3fcd63f141d0a1e0ac816700020a1c5b98a8d16aa23bc9b28bf116ee2da45b187350ff2019a5f8d63f16a92d1e27392ee85ff184c9a342878e5a078c5a3815902ce000438f87110e3a1c5c17f82df050e23945f88dfd060e587c0a88f250c7e1bec37c84cf255e13e441987730f9205cca5b806126c307e41134f258b9e17349b04dfd8e5a00043f387df10de2d6c310863f0cf6196428e4bf18e5a078c3888c5922ba0c1cb0f81510cb205bc1b987730c4220cc6fe86fa91cb2a2c5928bf1166d0a1e3968b5311ca2a049b28b69050d0bfe0ac872d168e059c08280011e4a3cfc8ae82ff247f48fc53d830d16310bfe18385cf0b9a1c4417f936191ba4d9418e88c0a47f0c741848a7e9e7f2a2c592831d0a82)))) (q (q (ReplayFast.packedGroup 6 0x13e43018833105e21bc3e794c9133e161c4ce865902f202922c3c71705ae0a742b3d2f503720b4225ec72d03c60c9c09695e10342277c45484cf09aa4d944f492ef036e41cc1ad42998e5a078c4f695e11c750a3614682e500ca00040f1872d05322a844618a910b9a173c28d84bd152619640a888e116d22a6a25ec28d00ca0a641728aa10ba22a6400085cf0b9a1cb438885c50e2e11944ab94cf10120b5c417839f25ea0d643e781b703720c1c19782d1152a0a4478492e7099a2a7a14cc5670b9e173403282e5051a0a6401c800106f6161c9868307097a23dc5c08b690a3512f61bd872d0e2212f22c3c72d007200042c3865d130d161e1bd872d0e220c9c25ec12d0342133c26a84bd115e15a67c58b8e8acf0194172828d05321cb40f18039170a2e44096856902a20a1c0b786210ede58b43e2832f25660a4c5cc429988ca0a6225ec36d06d6131447d42998532173c2e885cd0e5a00e4000871705ae057c97a8359036e06e4183832f05a23c2425e898716fe2dec05c833f02f6159c0b58b82897b1cb409681a1099e13540a4875f13290a6601c89970ebe2e12146c065051a12f42328622851b188c0f5835b060e0d3417280650d02119418380d505ca019401c800106720a343d7810105c2075c396837b0b0e1b6c5c488f716f2137c9b2815109f206843018833024a0a643bd46db8e5a075c09695e1034223fc26784d526ca0ae45e14681978e34b45c2462385ca0194311868109791ac63fc88428d03188c340899b059e261a340cb950e5a0b3c32ec84b16f1188e3118aa100021c5c461936505ae4bd41ac81b9128e0ce2311c62300021c5c16b92f506b206e419c82d1053a0bb2311c039178e0b3c71d458797761cb4af08b808ad32edc1bdc72d033d0b9603282e5007209dc140837b152d10ae1228f5086f70194172803904ee0a041bd8b8d050209dc5d48f8b16f90dee01c828104ee01941728ba916fa0a0413b872b033e2e840f185e1064e04b40d084cf09aa2e945b795c117450b961bd806505ca00e413b930d060e0cbc215806715462e6c2328b9305670a4c159442b86f601941728465007209dc21584bd95223e2c549442b83ae119401c82770e5610ac5bc86592b6d10ae09681d708ca4c341978307007209dc2e28f8b171605ecb1082512c464bfc0ce437b80ca0b9401c827706f655341f5c06703d60d6c1838bc91a5a2a8a1bec59504710dee032803904ee0a041bd8bab0b5258321bdc03903c609dc2e2837d06f62e221bec2e508ca00e413b8b9503c61cac01c86db11590dee2d4962085cb188c01c828304ee1784b1d895703c61c5c9ea962310b220cc16b87c325ea0d640dc830705a2598414895e6833f078c26e88a5025e4d7c9cb824d106206bc97e819e856704b40a881d702de1dc43e082b2857710bc21096ac85731094a6f42b782a20ae415d895d12c64acc31681330f8e1f0415b42bb85720a4c4ae42b983ae054432c812d11c205bc4e0876f052659fa094c4e525dd01962e9803900ca04a415c8a730502296a15cc12900ca174c01c82b914b258c451e42b982520194000803905020a0c4a282b9148619642b5872d216607744fc42b98ad622cc99c85dd14a2175c2ed871706fa1a0452a41ab89ce1094a3c861e825300040948c5f043e5ac2094c0650ba600e40948a7305062542094c5dd0ba6019400085c50e2e1cb409488bf129e22f453088bb2672079c05c860309fa20244068833105e20ec52387c910de20141a08659100e0f9c4208a6d06ee0dec2c3815902960294959867b147a1e142b482930c5612f435841298e5a019401c8283101a15ac4a08659216602f60ee893880cb174c01c8065017a04a462d963100cd04a603285d3017a04a40f5806706b620346158151035601843ad94a915761c0c3b78c850f8a0cbc1608293188106ae2e98c2b02a207ac1ad830700ce1c4497c92db012a0edc1e48afd11062b4c26a8177099631fa094c5dd0ba6319c01c89eb00d202e4033875d15f902f62e98065000200e4140812905763efc05e933882b3220425440bd83c61cc405e8c1d02a256fc5388ade817b17742eb85db0e2e02f41be80611e2a3152094c065101a04a40f58c5f06b606ac0ac92f883571cc412c806104321d6c0a8961282b31774000812900ca1cc4406806703d60d6c18381e309fa20c497e889711aa4ce4419881d0bb61c5c96d83b707920f2c4608ac715ce3554a0d877515e904a6032880d00720a0c4dd879500cd019601c800102b20ae41f581ab0ba609642e282e500ca180c99c406581aa58a40f188ad106621bc39686591f160474b1280a50cf6019471685690f661e4483881290e850b96495915d0642234a0d5c5d302b2000496387170356197410f80bc857310ac000803902b20fac0f188ad106621bc14085d3258e175c2ed85dd0e2e0ae4172856b05be4662172c2e506fa018425994a32482054cb0841ab840a06ac113442b8ba6078c01c83eb115a20cc43782810e5a000496385c511d215acb10867d014a167c2d482510c42307c2158d5491d3000401c815907d6078c456883310de0ae438b81ab01790ae6140872d267215ac15c80a50262246a3bac6110c7e12d40b0442b879213ac25a8fb687d705640f5835b18be031400096b10e3e1c74030821929460faca03415983c6) (q (ReplayFast.packedGroup 6 0x2ebc04e8327025a51840c792f506b206e41978b9b067e05ec0ce8779100a1d241f3815302a20ddc5df8b93256a222c254418f80ce2a8c096800111fa4d9416b8b9302a2063c5b48bb882e7000400f803904ea01941729663114e4d944b5812d02e60d64197837d138a08ac0d5417392d604b416b81731375063e26e968482e705442e889d703c6173c2e2871729825a144f184dd0eea2d6c4ee401f803e05cc986832f0216174401c828d000217140f1872d04ba11940c78aa705322ab20c7c5c50ba2098c115872d03c61b1c1a187110e2e0dec0bd818f056e19640fd82b9120a2fdc9b284e728f20cf215cc15103c60d0c05f874905710ade2e887110b8a1c5c5e7890128ce4d945e9863f0575063e5e889071212063c5fa42638e5a078c5ef82991795097639681e300ca007c0b9930d065e0df4183810b051a00e4000846504ba0adc11582630266596c7c5836a84c70adc39681e304c60dac0a886cc86d7174438885c50e2e232c55e936528ce18fc15d8ac0856f3e2c55c425d8e5a1c441bd8105025a068426784d504ba08ac1318b6926ca0db41b584c51239098e0a184b51fa1097648c88af182906ae000937f1f9505ce08585d1003e1b1c01c828d04ea01942e281e30e5a05cc0d5825d065e25641bd826284bb00e413a895903561cb40f185d10d8e00e413a85c506f60974131c8991136268c4cf899d045605ec0c7c151031d09761ad81b70ba217341a1871106064d1c4d1899d0476024496e80bf02a213340bc89a88357174401c82750b8a1c5c0d582d725ea0d640dc830705a20b4c4d18959133e0a440fc80bf045605ec13187a705cd05ce396810b003e00e4146827500ca00040b9825d060e0cbc25e895b112222bc15b44bd84ea0dec082889f115e26d212ec065051a007c08581730e5a173401c827500021c441ad81b704ba0df425e895b11222574149936504560c4484786132c120ada25ec72d04ea1c441bd812d064e068408284cf113e26d451f86fa84bb0c0c12bd591047505ce2e785cd007209d4000871f0e221c7438b81ab06fa05cc18382d725ea06dc0dc82d105a63c2412b889112ba4d541158613214a18b45ad896284af1cb438f87110e3a1c5c1bd812d0342133c26a84c9114627645b4935483570cbc0b9c2d706b1042e00f8039051a09d417280650002042c986832f0d8e0d0c38885c50e2e078c396817315662434487890b17c60dec232822b02f630045eb865902a2063c5fc8d750c7e07ec0d58c0883f719d4408418f8cb20d0c05f93db0f5621d44228263014a19ec35586ad03f6148497141738e5a078c986832f060e17142328173097a19643fc87d3106613e4267810515a208ac14992652c6e0b9c57b87cb02ee20840a48409083e530c579410583c61cb43fc883309f2133c3d081510cb20d0c096810502de18843b78d550f8a167ca5b825b04ba1e0c0c78256897b1cb43888717123e2b1409681a1099e13546139479097a30846ba833d8c7e0cf225ec1e30b8a1c5ca3384fd2b7e3094417814b083e20142548377284505ce39681e302e619640a888e115d60acc61e4173958a0dec611410b8e5a25a40eb80390e2e38ec096832706f606844ed84cf09aa1ddc4f282d725ea0d640db81b9065e052444582d0820b04b433d946b10d9007e00f828d05ca05cc2e685d10b9e0414986810b06710a6632c815121661d6c27e8397255d042e17281730b9a17442e78105261a0c1c00087110b8a119456482e10e5a078c1a1898f097a2abc5568aa7118e231446480bf0cb2054428d8603053213e4419882f0f9221bc4208749296e58dc052867b0d4a042c0fd85210ed10a6626784d305322ac225ec98f03c6161c7c588cb157e12f428d45878c561cb499744bd899e134c5618299831210942644105807209d400085c5020a48dc16b896d04ea256439681e304ea0d0c4ae895b0d52196435841058e5a078c13a83430b8a25b44ac889112c2146c08280bf0b0e258c4ad865902a21fe441988430f0613e43538177099e4bbc4b34173853205ca15cc82f11590a6623288e482e700e413a8968803f1cb401c828d06860b940328001053207ac62f835b06720dec25e85cd0ba20ae416b801f0c0614640b98c0517fa2f6c05f815102f23034094c189025105e626a817d255105ce396833905c200e41bd830703c6171426f84f9106620c43b987c925fa21940bc83ad02e605dcae78181280a194c04a915482e7078c38881730c4e0c120b9c71f0e3a08ec04280c103a603e40a5806102e5189e14892dd2c6e2f54311c4e529bd0eb626f872d19aa0944a3f417983c61cb426f84f9106621bc4178bd1120e24245fa8659014a02fc0bc401f8e2217442e693650686007c01089171202241411d82a509be054405f8f7106090ae60f5835b06720c1c39681e30e2204b4af081a1099e1354232862326ca0eb415c8c28875b0eb4639462386da537c49a44bd83d60d6c19c82e1060e1cb40f183430b8a12f4486890b1822137c23284f903422f5c419882f024a19640a887c910de210433d94b725661a8c3528627140512f60f5835b06720c1c39681e30e2204b4af081a1099e1e5c2328c81075b0eb40c494df2896504214cc03904ea0b9403282990ba21cb40f1803904ea00042e2837b097a26bc44e89a31132226c26f9365017e) (ReplayFast.packedGroup 6 0x224631484db28c9223e249816491073dec06d8ece9103275419589a090eb0c4c18a8ae090db54b44368c4c83c307840eb895e90db09e45db48699396276c13d899090b3134c56d485783d213f20b3c72d02cd211613d8956908718ac33e4841823e10da410ced9072a46021b6c06906d9206613e8a968db7196436d4807806601c23efc62b0c5a277a3e5c1e707e51f1e39795bc8f831f0418f832512b11f064b6831d135d1ece3d989868f7b5434142827d16f91ece4d5827b13411e9e0eb812d2b2d10a62f984288f2f1e9c3cb89928f4f1e9c13e827918a51e9e5d1828517791e5e4e6827b13c11e563ca9547128a09ec49e479594b2253c13c8a2e8f07045423d477b91162bc423e477989d6193a3bbc17b1a691dd602795248ed30614744434f8e660d3a2f2c21f042a0b4a1cdc5e507351d7e397834e8ebb374c8194743a3b2178c8eb47239e22178c78946e185762fbc61a831315b91b6e39787bc8d9b108c25246b183d207740f189f88d5b485478d8395245d05ce16881728d57478c8e083991dc91a967869201072a48a2351cf0d24820e5c91446819e1a48041cc92408ceb14b4963465d8a5e4b1a0d0c7310341189e2a983888b4706e4ad243eb8a120faa2c3c12f18991466155914489c345bc7f782af227d0db651b89f9065629720acc717095205641b68d74897b0c2418e831f15a90dae0dc88de8227044c1b544298a564b1a1f5c50b0bbd0f96608832515650dae1b594d8875b191c6aa437b8e221c5c28c861f0852008a1b5c51905490cf6548832517110b9618e830915290aee15d8ab3061a2f8a15dc31d06122b420b9c71f0e221c740b942b9a46a0e5490e42b78c264c72041c0830102074a159c0110026034a02cc059071909762ca823a833f02340e941738ab20842094c1dd2ce90196b528210803f05cc01c801f00ca067c60c846504ba07ac1ad83070b8a04a4197837d056628bc50f89f314462884395817b0cb20a4c93295a3145a28a42739479033e019400f8a2f0072097400085c50b464b1c12285e321250ace38885c50e2e09dc5238a3d1402293c32c82930e5a08ac0bd92652b460b9c5378a670fa6139c3e493cb256629b40a5841f2cd6131212eca7304ee28c2094c19f0072007c0328129145e287c519967113e504a613b8a3d021729d41678a00820b06dc42b401f803e067c01c812904e60b94032825d0216316c9928add03ae04b4193872d020a068460d84cf09aa315c5b78c5302a654c40b786210ede58b440c833129861024a6f425d833e00e4094827305ca042c62d8add06f63132085c01f033e0b940b981eb06b611940858307065e2bf46158c410566019a00fc19f007204a413982e500ca007c9928c5d18b60b3c56e401f82e607ac1ad8307033e0b9400f8c8504ba2bf214cc47d09061844325428d88f6045409f4021804250549b2419f82e610140cf4263873239820cfc173000207dc98d806f01f505de27284c4825304a403282e5154204a41728065178a00e41468177174d04a6032819f0252098c5518173261a0cbc5cd817b00ce04b400088fd26ca0c1c5b496771771098e0cf8173025201941f5425d9a5a019a0cfc01f0253019401c81291752589c5514129825205cc03280390002067c54b825d16d2230c9b2425d8b7e101425a915d049e490a0cfc1290b7e05cc20286010abe01940eb85bf00721c44396819f06420d3c9b487df099e21bc37b86210cf9067e00088f926ca2da45d0872d033e00e2094c065007204a45e492c9175107ee0dc8c82825304a40328aa50252019401c9071152d04a6032803902522eac0bbc321282d04a639681d70072000419684df09f220c441d92fd10ca1f941d68869174a23e49b281770252139419b837d172e42bc9e8824b0dbd05de0eb872d09be13e441d87e510d220c497e832d28c62e8455a812f04a205d20b9c065007200040b9819d02ee09d413b8951111e253c9b2825d127e24e419385bf03f6250c0bd95a316d2252212ec17702e600e413a8953127205cc01c817704ea2544167893e82ef01940b98a31000222c401c893d050628bc9b2819d02ee287c4f983270b7e07ec511817b2b462da451441fb8e220cbc37c835b0c2606dc9a34177946627cc0f385d1144e02e445893650e221714196809d25b213844178831100a4bf41f28d53280a0e7c5168177099a109450f8137145106764d9827504fe28920b9c17300ca067400f803903f609d44b5817300ca067400f803903f609d44f7872705ca598c19684df04ba28544ee425d80720cb4000827503c6229c9b292d9105e1f3ca6489c50252019c4f388ab04a250620fdc06502e6067400f899900ca2f2401c8aa303be02744558066833b00e40c7819d000200e413a827319d222849b289d512be078c391827304ea0cb426f84f9105e20c43e792fd10ca53241d689bf139e04a44e5812f0c5205d412886e0833b06744c6899b2c7e255a0cec039031e09fc5d5872303be533c41d87e52ade48ca0b9c065007205cc0c7819d03f609fc5be827f112907ee0ce803900ca05cc4c389891319067601c806502e606740c741ab80320e320cec001007209cc13a8ce911424d944af837b16d2272a0c7c18f133209fc5d4418f84ea09cc4e9417385ca019401c85c50e2e007cb3185d103c6019c0b98aa31332))) (q (ReplayFast.packedGroup 6 0xc245814b9b803a004c09f4b95aa0a36fa4d9ccab04b63532412c5cb2981206e4d98f2f03323d62381ce1f0e06379440d804d104a2e546614b9383e201e439b4913890212ba40dc7031bca088c5cd47898d1e12b2381c3c507620f0c6788e0d1c820d8c03d85830f120134381802717251c0e02287031c86550c7194703975e37ec292881b042e34dc2a489130e06345c69e8e329727088c6614789878639041d88e0d0b060f14678807b06c6157c673851f00861c0c0168789198656046fd8b931c86206c48982151a6d244e0f78912972753ac7194789878a33c42af8043005a1c0c1e18e410a3e339c1d88e0d0b0601ec1b184f109de13cc5c983971bf610540f7838907161cec0078513003649cc3c484392a9238ac15e860b054a36525d7c4f109e6061a5d1c3cf0bf92e6e4128cc2972b0e4c6e74b9389e213cc024804b198d209627884f307320e5402681871bf51c0e08481070e05206e30386050e073654ad08e2a8c8b1c742fd83c30bfd106e302841a897f2a6497588b2891706e497a440b8e061c04205848b097e209440d463d8c8a18f428d4b918696176c3904b8ba6ca17fa0c3c54f0711060e0c3818297071a3c25a4b7f83d60d5a5bcc1890d860c02324c52d0c9117662ec838707f9060e0c1802282ef0eac0bb4b6f87ee0fe4388945896d70624a1246bb8d761afc28d4b698a9a199c28d4b5b807a02ba5a0c035180508b612682e304b608b2599c583074926de2e384dd136d2cbe26f8325260d1e7e0f8879e964318ec3208d7496170d2433287209603195438b82c303f209c257ac05d15e92bf6331869895f342d485d83971d252bd62ad838c95e719ac2534ae785ee5212569c5d325262b4c13646298c52507230cc6190c2a1c8256ac6670e4218642544ad3819208f2564d3410a9e016402e9292958f183c3068720958b14ec3284ac38d720c121a8c1e504fe0c2c1a84ac19b6636c40e94abf8a5615f255ec73311512aee330865f0a352ae69c4865f0c761a6255ac66309561a5a556d559254e5542459c28511652a960a9962a953f077ca434a998e62533a33bc72b299e20cc41a886f10b619dc38585ee952b16bca208002952718ec34b4a73893a016c1c746a38cc6129a01fc6a50d4600fca7c41618a1214340b09615086e006c1c6486d9d5e44bc1cc910290d321b44344a718b1e0eba537c3890c4e29b62ab872094bb4ae42be4821904246323ded0e521d21b4c87547b38f7a1eca52ad45104e217743134a4f80464e1402a8270948f120c697847c91871cac4614a3fa37e47741cc8ee294674bb45924a218a5a15f428994f692f725ec510828504fe2d824bdc97b139527ae4f5827f16e528b65118a2d163e0c245a04a2d86360c2c5f04a23969a30c45f5497b93b60a044bd4a21969a57b46264905920a489250acb551f7e316a484c9092205179e2f38bef050626822f3c2810bcd280e2898058928325048829137089e3f8a4f4c44b2201279e28485110b85278e88283991d6127868829127088a3f8a3c0c1d9065a02743c049d78b1a170a4e9c7110bf5273e38889c10bf5273627586fe918b1cac46248a983d222a22bac5750ade4bea4e2d43b287a1f6c3d549c18ae215dc97d49bd8c1201324ddc57b0bfd26e697a81bb252526de39881dd2b0526d62a5953e9367065c0cd8fd693134f647b3436986d226224cec7310e4e31724ccd13522260e4c88249378b2a24da0f0c1df03c123c633288f0932b172ca11442f8cce10ba4c9c66f1ddd1eee0a887ba931f015cae348c7918e588a4c6c4a9096526262a9851a92bb078ca53495380ae38fa4a8cad909aa312a4a5c55307ea3a0a4a3c7110e2e12a40e084c89287111c7cd4905a4a6111482748af920a22bc9ab494192823fa42248fd892831134225910a8f3f16243cf87b6927b1cc49de85ec926f1554a3649358b06161484d492d8aa60fbc2ef492b878e1bea430c86127cd2496873891fa1b20e64750491d88920dc248dce5d07263992458c399072a48e2430c8611161246603f951a922f0b8c53f4913809e4cc2488cff12006110c7fc490f921e113c22291a2921f46042239176921b18143038ebe9217242c7388e75088639fa485c90b089e111478c490b9dfa111c7794909a266113c7f049078076117c9c94905a6ae111c22791009203444488183951d5d23fe8888eaf072e44ba47ec1dd1a6923ee7559123073243fa47cc36b020a03fc701805891ef23dc7598ea707263a9247bd4bf072e0e6487d48f5a2ea3b3c1cc919891db59f474b48e99dc2475c1cc91bc91cb099c12e48c187ea4bda420ce3f1182006c21b461d8c3a2102470c40311dd237e2c2824b00f2510c05148d5a1b2436c1ca8ea091a743fc88683932245232e83e824b21ed232612392612111231e39893ba8eef07743bb4127824e12ca462d6230ad64eea461c56b0bdd230638b855302c2189a45fd03b0886408245dd111225e0e4c8814587917629642c38adc917b05f426a8d3e91772b746268c5702fa59da459c73306a522c639985ec915f4afc7ef48a9a8524ba2453c3951f51228e3988912914304bc6f4489f83d21cd4a16445d86ea11749a3489d896a108c25944d98d4e05f426c84be913729cc0968afc911b4b644468c068eeb15243ba48998e5a47fc6994897872a3e7244ac4e70ded) (q (ReplayFast.packedGroup 6 0x1cd4a6992eb06a1365690e8ef71b1f0e5c8fa4d6f81a24a1a6b1d009202212e4806435d85b2199416881b906b915be28485130ade26ca6a6cc5506b534fe1558a7a97cf0c943b144bd8ec612f45f34d3d88022bd269bc4eb090134d69f28e3f04e134ce37487209a5f14cc6404d2d88062bd2362c619086d0be683982f90d89345e247848087371cc42b5839a99e3077426a937299cb137c0ee93ae99c31a6434e8643095d08fe2cc82f7047d331e2c5858d0e41330e0a894a886570cac6964cbd8ba617fa641c32112d9320699c851b0b2209ba63fd66f140204dc51e4c678b1616449ef4c5d8a1654aa62acae70e4131064b48279154130f66f892750f6d30e62748148983f057460f46cd8cc61b32618c7170d39285631d86410a3527aead592048ac328544f58fbf0ac130ae1958c38985341142279258984f155c331839080130914004422f9f261a7a004c25b0b0a38b4004822e984b0e4428883ae984313ac2414c1f8cc6129260ec27125263056000886a97f316445fc4c0d839209c2601d05f04b642725fec24d0529294e01f8a5284630b8c700823097f3366411c808904e12f6e0a992d3154929ae062827094d351cc54c4a638b22355a48ac9152c4523262df938e90fb0c1c7a3887d1191297e01c85fa949b19bcb3d47b1a27a3dac125908a8f331b04182428b8f321ec41454a4587d22bd251dc5130a1a15f24fec25b040126ee1028270935b47ac22791c2917309242d89275264122b60bd831903451f5628585170ca11ea614289a48f47096c71747a188e6348a3c0c1990ec753d425e887515950a5e14b87b9044919fe22493f8852f072c0e781bd038a2b0410f8221197a0e6471a41fd820207bc3038107107a1cdc0fe82968c47088456044c189e250fa1a0c41f0c450b0621d8143128106b60b1866f040a0b52074c53303ed038e07181ad01d10a4e1a081510f09097e05c93e084ab13ec4d684c08177174420085fe807f02ec533803f14d20954a7289bb07960a4a12aca1304be252445c803f14d202ec5338255145209d44fe809d0af61744b268a5f291e29ac320863b26c90a4e509825f129222e401f8a690176299c12a8a2904ea27f404e94e5137616fc1e38a6b09be3d9212ad4cb037e0b742bd83450ba64e3c4dc85bd0b6e082455d851b158e1a6205dca1304be25244fe809d04aa28a49d28d6314d602ec149425584be25244fe8255274a29aa12ac03f14d227f41a288b904aa133c26a8a6509de1adc16086f70c8218ec99c87210cc62aec173c3ab2c690b064fe825509aa299435b84ef04be2524141809d007e29a41a288b90b3e16e42e08f5f1576297c2ee872084ab097c4a489fd27ae0c9c51d403f84aa097c4a4803f14ce284c4fe93a514d6027451480bb1ac60a4e52684cf09aa0cbc5f28a6484ab09542cf825f129200fc5338a1313fa4e945358283013a20345228a3b064e4f5c26784d514ca1adc37b86fd065e2934a3c82932b323d5212ac25f129200fc5338a1313fa1cac141809d03b23d7c5ec8a5f145203442ee880d04e24edc52281f9045228ec32c832704aa1e843d187c90ec60b0c0d980e4807f097c4a489fd1426027433981d9007e100425a8a5f0e5a22b405c8833106a57ec437926b058228a44068a450cb219fc2af938f07960e641e18f9c807f097c4a489fd1426027433981d905ce297c05c8781058203940708a29003e01842ff84b5159200fc7d6478193fa097c4a481d924d620d445642e784be25244fe8a13013a076439688ad106a49ac1608a2927e64a5c532859f0b7e13543c08a6a858309d405b80e4857f1ae437e425f942607ac15f825f04524bd41099078857f4c3412f8a2904562934a668a69065e29ac326949317f2317c15f8c5f080a087c6da80fa857f29ac53385a904ee44f489b83c707a2500a12fc46513fa0d1445c8a4517b629ac5fe8a67261a317c51d8307065e29340bd829305ce1f4c3ea87c90f524f2c53184f118060b0415f81b303f24dec51494cd180a097c390866b0cce4e24a7f425f8b8a007c12f4c058dd6273a601ca450cb253345344bfda99a29a42b58a69148a2ff45268a3b052627f40bd8a13062e0b9c3e9886f0e5602925fecbdb14d607ac197835a97f3137c4fe4bf783d62fc610f92f497bf3adc89d839922152f6e51d94cd13fa0b3c5344bd78e4e533a0cfc2370112067a5eac2d90cca1a725e9c27d0b921cc49dd8a9892231cc4a1b8a988177076405d490f921e24425e8c70f05a12f3e2b985790a352f361ea8a7107b52f0e29385230a5249725dfc5110a1615f25cac66505a126ce9b285fa8403551410042a981b6028a14ac02d032a029a112cda104422e546b7822504f60d1c1a589b30472145c1a48237003a0aa46c78bbf1bd634946708251267a376c1b1857f195607bc38f8de70bf6151c6a0851f166e2d1414a8848844b35bc5df8deb136634946708251039e06f41a583451786178cac68de7044a03e25e1c3451ade2efc6f589b31a4a3384128871f29fe2d4a5cac34b1ade2efc6f589b31a4a33841288349160a0d1c11c8517046e00741548d8f179a2c1a4d9cbbf1bd635bc6a689b3048a2f0c5ca4bcd85262c0a5e1c34b068e2c1c1a28b090e2a0c1c18782e3162a363c67286f8977f35bc1a3834b068a2e5467d8d4d136609045decb09160e) (ReplayFast.packedGroup 6 0x88423a8d0d06b6133c0e38043000a1c4c27884ef1b8e1e0418095710f7211f22f4c53b000a133c38e871309e21c64279863f0dfa16e40fb851b00220e2c2ae43e18a4600c41b840a1a56200c44ff400594ee17a405080050e96001402683e1126256046fc45e9800a1c6434e821f000a01341f085659bc612261cc8cbe800b001491981bf044207440e68413838e2b02050c0a109de24ca1f0c41307c20132209c1cd14ee06fc0e881c70c450f8653b855f00860f841d883c5000a55d47148e0b15d233ba1f0ca771c35028600284f1014211041f084130f1214e4a748d1488270284220804287c3340c050c0052aea02846f0844b0286344a0b5c3990099028600295750a720284a748d1281430014aba8cff19a1001605084cf0e2613c427784f30dee001453883b9003a10cc0b583e11c6210f46f743e1887e48ba0b5c713099e028437b8005076a13cc1df839f0b3e16fc0e881bf09de05ac5af8c6118de490c07e89d882d71c4c26780a10dee16fc002839f077e0ed426a859f03a206fc2798ae315d62a1492180fd12c502860b580a1091105ae26884ef09ba136c57d4005800a104c0b5957307c211342b243e19a3e389c22583e0882710fc21e8e2707c30f0c6f7416b9c62385c22483c31bc100162cf84cf0e2606fc27784f30142122437d85bf060e00140b58ae315d62a142e391f512a2490497a94cb05ae294cb2d8aec82d71c4c26780a109121bec18385bf0b3e13c427784f309aa07745af8c6b18c231bc39885c7216625441978c3b067e05ec20983e102d62992209c731279213bc2798c610b8e1cc438e85e90bda387c20a827713b207e45358bb4800b02840028488814313bc26f9566800b385426787130df616fc2cf84ef09e6028426a81dd18c231bc70385c7079633ac0cb80050abe5472050c3070b7e167c27784f3150a2bac5718e0707960f0c6758ddd0cfe00bc3f9875924860284209832f23fe2542921c5c70e624f4c9418e1ea48313bc5ff84d5155d48de28581f68acb345468f843f0892344c2b28d0aa4671a3c9a7522f88923782914c22108e948769bf853108e948060a993a2a3ff0a0444f51f583d242ca172c27b05c947ce024804b08294776302860723b33784ad08d90a39713ac3219358a37f10dc30886b30df5211e3938846a34716dc2de851aa33316e42e08abaa31b0d1430c51898c0e149436a85850c6e218c93f8101046145be29e937ea2cb00cc403802301e2020a89fc109088a1062251c52908921b4ca9a885c894312840ae84a29a5714b43488d2aa27b1adcae251238cc61a6a886c1d9013a502a072c1e701c943fe39885eea1ef21dc93b9506a18b14b432850c18a56170a71bc05b1c6d42ee39893eaa16b062436194df086a0c02859c28110c142be048859b0475426e0678022a12b0c849b65093883e4ecc27393428ccf079c9d444a189424bc433382a48517090c1458e2ea11f17ec640c7170d31230e0ef80692602230a536c55314d9005e00b8c809a5f005c6974a15802e28522b7c0170add422e00b9454980b005c6024bcf802e2f3a31ec0170c791aee00b86ba96d3005c5b449b3802e26ca0c1c01703052e2e00b8b8a949f005c52749cf802e273a4e0c017138115d600b85749573005c55c4abb802e2aea590c01716411da600b87689aeb005c6ba4e47802e391a844c01729c141f600b94d8a0ef005c9c45073802e4d52442c017110941c600b930aa0d7005c97d5045802e49a2329c0170ca5008e00b80228a37005c28d503bac9657d281cc1532c15405e00b92a50b3218f22d7c6d30b5d0d4e0f283528cb7077432d44bd869a12f244ac6b7112912fe0f484be936b14b44da46cd89561b3242bc73510ad3f8e35b96808cff14a433f48b383ca22ca549c65f1525267639a899c9f7f07749b94fad83ba520a3ddc1f30f75229639688a49157075c4554f9b8b8e58f27b8c32d27553d7e0f8945e90eb0c2443a4f438e5e02922d5c5270b553cfe063928486a709e41a94bd98e622f6278dc02f29f93c6616e83589e2b06ec97a4f1395860cc2788d35905a93c3639680a49dff123ca284a41947a16a45204ef78d0a1c823bfc2450efd3bce2fa8ac69ddf1c5c34b4ddb8cc2157243fd0391bb621fa486c90d1d8a182c78c481b90364e0218cc31917e53b967c691d5032e402a771c1630cde57e49784ee19dc23b6c1cb91c49dc30e541c98ee897b3079c5ec4e118e624e8a5d8cbb11c220e5c83548a98e6a22a276cc39519493b2e39a88469d7f45c48be83971d913abe76583931da93aae1ca839923113a9e75090e7072e436a74bc3ff080d196e26e865a9d2715ec34c45e58cca1792744c09d04563d0a73ac7110df539761cc90c09c8713ac96f4e418cca0b4a71ac70f0df538ce0f4872d2d3538b6395856b253d38ae22390169c3f0a0c2f64e0d825a22f2700c77310de05bc158867a9bfb0e4c7ec491183ce24426fdc1e7274d37d606289ba8b97172ca334deb86324dda09ac0290a4204d26f4c6650d351e7e12d879e987b148c2f18c3c9bcf472c1c991e297cf1d449408cb6897b2f9c25e447788ee0f626f2c70f0d35376e8238445249d373e34c8dbf8e1e1be26dac3cb01fd36ce25795550951143e2e388a2802f143c00b4db1a3ba47a421e91c48dbf0c6436f4da1a49a4854221925486a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71e00287030f42013c00287030de6073498b84751b26378c695821f091201320b5c5330835055e002870308d211cc6f1404f88ea0014381816b009e055cad08d9a809f073423a804f043e32841dd804d07321ee46c8404f839a088438981c7009e0c0c100816b0f720d9c10f81cc86cf01341b385ed199d0d9e02681cd000a1c0c38e86130a760a8c16b82db292a4c7423486ef10da17ec37085e31c71013e100816b039a18241dd804d00861d1410f804f191a1ee41cc8ce2809f26f40e881cd037e087c30480f903de010c24384f109e600b439d8cbb196a32741b2810900f62ff43a88737008e013c1b3473b937a01346738043090e47cc3c9873b1aed1e4e0218195049a50aa39dc07b06c600b40f786131af6042439d927329120af44b047458c1208a40e68d1d19f21d1410f8cce8e8b0654016807b1c6204241b281cd23e6084c6a18d8903de0934a94420182d6073491480050e0637146848dd506ca042430982010d221feca7b4201909e182466f84871b8601ec0e692291a1205ac6ea821f195200a423a82b50f7e1f14309871d03a213c40df804d137a339c8f981ef04021d1412c879329120af49e582a5003a525c2fd8d6d06b603e43cb484f82d6375429d8613039a00143818713038e0c0c15182db292a1fee2348dc68c1300f40e6871d03a207dc285821304e231da0b5c3bb00860ac40b587b91b8105ae0e683bb00860ac40b5821f195105ae0b583bb844207360e68dbd0776367c1588d070f12010a1ddc3bb08ea363438e81d10a62182417781f7042e004c13882368c130eec298931b1a92336c1118ca50e3a07440df82171a4e09c46b480f904b6090c2b2c0db12dd0eee27784f108ea3634ab88daf039a36f43028365000a1c0c0268ce70a42159430480432636111c66d87fb1a9207c44278dbb077636a43dc85891b4620f43f493f8909f07346de8ce709de13c423a8d8d2ae236bc3028365000a1c0c20887e91a7636b41e08da28ff706fc17792f50665182627784f108ea3634ab88daf039a36f43dc8da30886001438186f51b7615940268ce70c0a0d9498d8cdb1a761fa42088d4905de07dc0098015047a145c1534565839a36f423a8d8d0aca001438186f51b76142c0268ce709de13c4ab88daf0c0a0d94021853d1b464ac43f484111a920bbc3fd801d0479159602680430a6e14f46dd8da319ce13bc27884751b1a55c46d781cd1b7a18141b292b10fd210444278d48839b11d46c686130e3207342b289bd03f20b4c4b04565838e07440e681bf126511d62b282ad055611d44b6942f1a0d11d668f896708e915964ec82af0aca367c6ea8d0d1b8d15964ec82af03a207340df81c70aca36f4304804d126724cc5604609855e36f4304853b0ed62e1a2b2c21f13b20884002870313da4c5c026856513ff00143d0870293db088402682af199e0e643dc8dee93b34874683896d8442010a4b5c011248d259e1108dbc904b0a943c0c01503ed0d9e1c58cb0800b0d9c0028da3104a01341cc8966800b20941b3800509e21c643c0846d2b15259e1c98ca52b02369a4b2c61312c3346c1524825904a25841e183671b5925861b38dbb12ca20944b3896106ce36a41d88dac92cf1e04002882508da0d9c6dd86d31b7925963c08005104a0d9c22b8dae92c31e04002882508da1c4c267859f0dee2ebc1b384f109de13cc25c8c6518f20de46d348258446258441283671db125861b38da292b7256c018802b1921256e6858029195924ce3478dfe904b2ebc1b38da68f1314c49bf478186ce104e0e881cd037e104a322ccbf072a378a09fc035027d188e1e28ba286cf084c1b345e9872e0e4c656447d88fa013227fcded0bc635c220dc5910de2170a005cb330016106a251cddd090e353a23ec4f10d2a12ca1b3c71d03a206fc110821f009a0034021827103de0d9c23e84a309fe03e42f485ed873237ba2f4c04d008611d400284cf090256846368197073235c46c880db055e256227fc2210086087c00681ef06ce11d40e8871d04e211f42518719039a001426784812b420b54026871309fe0f2c37b85fb0bd20e646b885e30bda1b4c6f745ed89e213cc63e8c69178e209461645e9873237b227fc475000a133c240950b099e13c427784f307a613fc04385170872006c6128e12894711d400284cf090256840268ce7008610ec38e8ccf195a3284290835f00620f843cd82af0c0e1fa43f78c8d094620f442a8ccb0afe18dc29b8c8688fb01340e881bf09e6191423e8cb9078a561a23ec4cf0e2607440df847d078a0f3c07f86f71c4e35e471286d30bc627b40348a7488fb074427881bf09e603e42038ced1af2065c06d896112ca255c4b488250ad609ec4ad896b05b2257a1b3c221008611d4006804d043e00140e881bf09e6566407c85e906ce11b432285ec86cf06fc0e8959901f214ec0f78ce7000a10ec26784ef09e6188c6568c8d0a460f843f487f12502203c65f845906ce2f341ed801301d10d9e656835f000a10ec267847d19761a4c08483670c9632d43018487076a1e1c64b85851995188e1cc84ef1ae2338c0cb80db12da134c4b345e984421c742f486f10bf600140df821f03a2566407c84cf09e6188c236874b880e0f6a311c2210e3a17a437885fb037e087c0e8959901f213cc2f6c4071c3517a611085e9037e) (ReplayFast.packedGroup 6 0x2b1c7c84c6d891e0e2a42cc85915c131ae53882512a323e42538ca7123d9263644e898c98d32aec34c4ad59dc22b548dc497b890225ec715879e84c73edc1318f9c96bf4a145af4c65848a42c2630ceeb048a3a4262ad0a7048a471a61dceeb04a2396253bca77268d2ebe5d790ac985b02bc00e8083092e0592612c5db1665307674882431cb12e1e29b8cf493ab2e1c4ea4bcd979a093c1268f8298272ae42e14bfd97fa0a04b234bfd928a0a0c52c4bdb83f232ac24482cd0da2146a5e6cf7304a245b25d7c2431f1d293e00d8a4e974712aca284b918e1e1a625afcaf51c252bbe5af832306422bba5c3c32319052d7e628832d15b127564af832d13a92cce38b8001003e162c4358a150d3124ae60e82710e22007c2ed8a1512552c2e02b8af51a692bb638889b50df52ba61a585591a5d2b8e0b281be95ab47341cc8edc958f3c5c7c349ed8b761c6437189ec95830d2c13385510afa2ae655d83ba94ef0b244984a758ab2146a538c399238d29be4778e4694db3e1c532ce5907323e4252ec057100d27fe2e78ab893fb2ea413b8c5a93db104c28d49d993b227b449f8137127127b6097813312b127664a489a5025a258a4decf692a451c163828b2492db1aec45c4967811e06fa4b0c183099103f60de81cf01f9256e35d84c492a73904169854d0af9141e0f785068017436c82990e903de1524875800b21c924cea918b930ea124c624482a49207152428348b98b2e0eba41fc58511711ff635d84ca8a0f160c1b185250c0a4aec3f5400ba1ba4384292858306c612e4302883f0a0e1ff4409800a866b073437b834706690aa601382a8893f127c3d648bf91a6254c47d4871a9624bac974478d82661cd418e878c8cbf0b742bd8e932c9a198432f91a329c9213e9a8859107ad05de20f8176830b08cc0c2943104dd20a6177888a8ff7181489f47bf88da348a3d0c2af20d100d601a81d28f3f1e7c3d0903f089240723d0c43d087e409a3cfc8bf20951e5e35c832f0df51e4ea8a82db25690fee2e88401250a0fecb3347618e5a029494e8cc28e8b02340df473b8cca597a002c00523191c8600291648e3b00145364719800a3bca389c005202d1c0e0028ef68da3001466346c5800a1b12365c0051a651a2e0028c548c8b00146a645b3800a16ca0cfc005033d18660028b908c2f001456a4609800a38222f6c00514b9020e00280828bd3001430c4559800a2b1a27fc00514dd13ce0028b0a89e3001495c44ef800a4b52251c0052aad122600286168233001408c4473800a4cea233c00510e110560029072882700142ac43e1800a1a2a1ddc00520e10dfe00292a486cf00149724201800a4a320e9c005251504460028110839b001439041bf800a074a0abc0050c323cb2027cabb0d3501360028e370719010e00286e30b72156428d400d8b2208e485793ee800b06fc0e684f1095e055c02684f309e20034ab583930a46010c01881cd00c2013c0028703087611a422a83e11c0a37dc3f487f30fde1814084880f0ec22154050913f255a13fc31a41cd82ae0dbc27984f1001a55ac6fc8931044601320abc157039a080470d41cd8776055e0068de32b02376420a81571bde477402780050e0613c427984b3095e19cc21d846b08aa342c6f08109037e013429086351bbe218c0e6880f19c610641b3802d06f20dfc4818736837f088c006415793fe13c40ab81be86cf01ec03c84a283a34da458d41cd800a0f24381407f82fa33c2006c00d00fe073465280050e0613c438c84130966119c34c8da3175e0e546d341cd89e212bc0e8407f839a01fc026923303a3003420941cd80fe0134002870308d211cc0e6407f80fe055c03f84f11a4606fe2578de280ff13c40df839900fd06fe002870308d21222006c221037e013400683991a2101fe2578cbe801b08840df804d073232fc0df8221009a084c006804309de00c4673839906de074438e8271000a1c0c27884f308aa32ec08485e91ae632c41b3838b2b3e17ec0238019196a525c03f8c9689ff075c5ed44ef8d9601320dfc7b9037d01fe1b181ef00fe27f20dfcd7103a21c74109827104420034026804f037e542c2fd84ff170a096c6a78c1318ed06fe11080050e0606fc1e38dde837f32b4671804d009e1c740e881bf01f235c42fd84ff01b626aa208c605082107365d786451bf1013e27787b9039a013c6f1839904420132277c04f039a087c65f4475ab2a07da20ac35f06c237621ddc0050e06071e2338d22809f013c1dd87b9039a48a40e3847509e213bc20a8d9b2ae2477a20ac1cd12da11d4223844f23b1013e02780050e0613c40df85ec87770eec0e68221043e1ee402684150da21c740e682210bf601343dc821f03a206fc3898cad09fe37b430480f919c6094406d89808c13071c3dc8def08ea47643028365039a0884026852119ce00143818609077a353c6ee82450f3d1c4e0e8871d03f209c40e68221009a48a410f87b912b617ec00287030732332c2f187130c120ef464b8cb5048a558a389c1cd044201342f1821f03a206fc07c8c8d2c320944a6582d716e611f650c8f8b166d0eee0e683bb08f917b637a882887770eec2af8377039a087c243c7b91c250eee1dd855f039a1c742fd821f06cd0eee00283c70e050d9e002870303a206fc2799589080d080600283c10e05)) (q (ReplayFast.packedGroup 6 0xdac82283c91225333e9e08142849b00dc10a824d03ed332e19d8240888b11142278fb4998f3cd47a084431e71330e27583d8997f3df412891a899773cc41289000996b32d4225844d230132d68bd844f236130962248ffc86c309041b08cb1195a309478a826e996314dcac88c9c995b084c16e801f04d932765c3832f1b3132467e982431e79323679a82431f9d31be7ba8243212d31ae7c282432149319685082431f0130ee227844d24292ec67e882431e75254684e82431ef924ae79882431f950d861208537069607dc00a8361125630949fa826f0386306a495c361276e14dc0fb80110f724c44109907904da38fcad743618a6e07dc00987b904824c44ab6834b0b222e1c20d8d9915ce1bd41b08c25044e082428d88590982537c240945112a10d86120853703ee004c57380110f724c441a5821327ca0d84433d5af0f231c741c6436184262e1c120853703ee004c6cc82ef0dea1b1c20d892b004a00443dc931b262255b412c80c501f629ac69a83b5003e14747f186730c06254421d8c290f220d847958ef91cca3c8c3cd8ec086c32ec402481ef10ce3e848fb915323fa0d84aae81072ca5219e1ca923524723ea43cd91588f231e4479585210c62218c433878b0fe24ac4742479197620e641cb955323f61e4429095ac985330a48118e7b072a40aa614cc2907320e4c73949518b0e30ec6308e228b0f090418387410b0e25440d0cdd314a6068456c4c3b987631866e9828118fd30ee60e8c2907320e4c2248f04985339c41cb9018983b40a481083951cf1306e198833b12622b0a5e6c66d0cd2146a343c6870c3228525d7c59703992ba631d833a92bb2574a4e4adb98524862563c50b1aad29de34381cc94e331d45758cd518dd27be5fc826c93bb164428d49d5803a05924d8c9b10506306a4bdc6f5067524be0e68305091219c23efc97b0fbe27741418c748fbf1f7c141892f18011f7e3ef89a492f718a44bd89ef050632124d7c233067125ee316862918220a0c4d7492b85ea02346cc48e785ea06fa42cc34b0b7217042f4851a8e83572412046cb93b20a0cb378c7f007d138e37581cc86db1a340e6424d800209c2120c8e7048209341108bcc84ff12540e6424d849a239c10f82411799093e13b8b7c849b090447387b909c6093c12694c4848309fc47387b90a6e07dc0088013006e525c1b68241193a323460e8395195a31843658bae8483239c13f853703ee004ca4b836d006e00443dc8241049a335c7298f49072a3d347a58f4f0d9717e42a792c5157e08042c68c1286db09fc29b81f70026525c01b88e70f720db46468c1d073231921b6c27f0a6e07dc0099497006e239c3dc8241049a324213fc8e70f7209fc1b68cb10d9614c4111821703ee30ec9f2801126820e5465a46cb84fe239c3dc836d19621b2c01b821503ee4f942848e83196a0e4c563825123d91b2e1b688e704fe1ee4271cc6b18750db6271853703ee004410b93e526820db401b827f0f7232a2271c36d0a6e07dc01b801104fe1ee4113820909c62b5447484010719138e1b6853703ee00dc1138209002255b413f834b0f7230941ac86ab15aa23a477f838d28a228fc9db80d1092a2e1c3658ae9080625ea1b6c53703ee00dc01280112ada09fc1a588e70f72088410993e506da174c7a9929317f206ec1ad86ab15aa23a41c6838b076a155c1e3848f27de073451f82fd14da1d0476d8ee71d764d6c76f84b909c64b2456d47418e820e6483391e923a245346d8804924411d0683191bb200a470c8a3804900f611043a0436d84264f94110853703ee00dc13f88e70f72216420388e884ff239c3dc824f049a0db47d1827f0a62088c10b81f71cce4f9400893411f5509fe126824f11ce0db47de827f0f7224ac11393e5006e07dc2848e832bb124ae473836d049e09343dc8fa3042a3c9a1b6c36d0a6e07dc008821727ca4d0413f8037049a239c3dc849e90b3031407d8c6712550db613f853703ee00dc12688e70f7257aa13fc24d049e239c3dc8221043e53143dc88e7049e09341108213043e29c41a585372ada07dc00a8cbb0ba63d4c9498bf9038606ec1ad8a7713aa09fc65e83c7076a4fbc1b6935d10b2398a53bca7709dd32ee3dc88e7049e09341108213043e29c49f284071cbd29c653580c501f6175c49594c491cf4c6ca85850b197631dc473931b0a1632ec63b85312a161ee410f8a710482093c85e4cbb99764c6c00091f116b532ee98d800123e20d2c298850b0a1200f43dc8a6b27be031410a82071aae008c0c08cbb11d22b5435580f518f606fa65dc03d263600048f88a6b040e008c1098215049e4c6c285800127be355c0c080c523e20d2c298950b007a1ee463c8a55208a06fc07a919a997312543384b8d971a09d44d84cb5a39e09447c44cb1a38e09447c34cada156090c7c64ca99d8e45841ca9162893f395c7ba83951eed016e02d849e994b06f40e780fe994303fc0e788f88a2b0e2c74184970a2a06fa64eccdd0486352a049c65320fa024a64bc273154132467298f4907323d42646cf870486429a632cf91048642c2630cf89048642a262ac71f0bf529c66308c5514e20e646324c87879212cc68b84b4827b4e2c09e4c8387323a6263ec769060531e679491f91df60e4c7814af995f231e472e8e9498f30e4c1ca8e9a958f) (q (ReplayFast.packedGroup 6 0x58493d950b2b3200f419a834516b60064108822706aa020c2ed8a73185a11fc3ef86cb208d23e6a888b5a82c3090419a8ac326361424a66832f0b0e542c0f59599007a0d1489e88f901da100c1e481d326b22ed424181610712176a561cc9101da06b4120931b0a1631dc2868509066a533419c950b03d6566401e834503a6176c1db83c927de100c04a8241060e321c02684832c0a21fc5614c91a636142447cc33503d60d1447c8e12976b0f2405584b50966120482284232c0e062a561ca7104ee2a6c5dc8cd51769062e563808303150cd63dc8c91035a33a419a80fb19ba30246658ac31a5a089a561cce922aa03ec120833119d2100c16d801f0692090435c8ccf158655dc1648ae707b2338c008801903ee14242858cdf0711338e5619577071a0e2c284851103ee004c66fc3af02920d04b038b47176133760d6833519d232441a480fb048214dc19d81f70dd600440099497080633463c8894499231ee40d68ce9066a455407d8241199632446048cd122aa03ec2018f1319af335c0fb8011002a4c7c1c64cd78a12143467b838c99a3090467480fb06620d1c35c8ccf992e100c3c84c9780220064a2481f6992314dca8281f70026005419894971586306c47082a4991b32341cc8c90981331e41288332866b4c241209599007a332c0d68ce903ee542c0008c09020a0cc41e486b926b20cd2604c241035a33a401e950b195a07dc2858c770bb6142464b8c08995b0d1c1984c9781ea100c0264c09848206b4665803d2a1607dc2858c7711da091419886b9158655dc9e08b4728192e961208307050209dc60489fd19aa2e92630c2cd0592089a613c70f05e60b52089c041022526e64dc8c4d04e62eda606cc09192e2b72604c28104ee2a5a5a4c241060e57744fe4b479832374c140966e95cf1bb40e64ac781ea03b40df424fa64a0a0412749b9850209dc5d0494595f2090c199491b979a0732453c70f05e60b423a0c0191289189e3a0806686670ccc48d8399114d15162478626894312cc78043339f2e3e841cb8e5a84cb4b7425041ad835a0ccc1328f53277206ec10992f48097012c2a29330866706b49c789b9035a09042df83329527112c3cf4a758f3e113c92849b993724e3c0d64a4f8f723c024dcc265035a3d4c10282092772070c2e9834b0a6e07dc4d8801512620c124d8c58d135f1af428d49458022293a489c4c10cd6146a132c265035a174c01b821521164dec38cc01b2595191628b823c8923124424044ad99b612d2132c1ad0ba6090413285fb0a6e12b41979592895b174c2ff85fb2ada14dc1a583c3078e100432292f5137206e40dd820915ea005c00287190c2e120432f84ad1e0119162e985ff0bf610041e383c32ada0d2c16e8355135e511c3228ae70f22232438c93189193244c2418481092212ca132c1ad119206b412082650ba60d2ca7285370b222aec0e682f7066509960d68265271d219e39c931a84cb06b42e9834b048214dcab685910f720ccc17782f710ce089c1048265002e32f41e384010e3217a40e68af50902244eaaa8f0090cf084c16f89130a6e4e3a246c1e312890d862f48480835b06b424683608bb72be41228c78891b00dc10a848d04d90d860d683610482176c6568227041226c4a6581b7037609bc0008c810a3a219c99383389363317c3dc801f1361176e3dc81ad06c2090419d85db044e082443393df136309bc0648b5b1691219e00f85d71003285464045db84820cec19886b9035a0d84183821320f209b4000801f0bb6175c28e8801142a2ff437b84cf09d64da46e995d513610936360851a835b219c0d68227049a031406692ca835b06b4433821518be23ac3dc83611691223e57a8f0090cf06b4120834b05ba007c109827101922b9c535944727ca087c3dc88668e832acc66a8c088bcf3cf472883991e69109e79e8251209907d63a095ee835b109c3dc824106620cec177823505ea0bdc0d68011002a00dc0fa85e7044e4f9448982df0d0e223c5634913ad4e2f3400f8c0d05a9223e1a582df06da2aec134851d0c3e07b444781be8bcf06b40fa842711d6090419882f7046a0bbc1a5820904ce29d42f341ad884e23ac120833105ee0bd417781f70a7600042f3908b003601c40fb80010a76179c13881c92116006c9f2850904820cec3dc8361044e244c0908a93158e0b7c0d693051e012b1e34b8c27080e1a92549c34b06da0b7c16a81ad26b21154258491384e20724120833b0696050c08a8cd706da4e7c78882de8bcf090419d85e706c2084c65f86f72bde4e7c3a0ccbb055e450c1288f6c8b0f2b1c98d44279996031412687b906c2090419882ef046a0bdc2138011008200f40fa80fb0b0e089c104851b1976090419882f50e82374c5a38cce8b0f03141b0821304e21c5c00f851d15261a1c30f8d5508aa031412687b906c244f469a858718c230a2213c241066208cc66580c5049a1ee41b081f70a7600045358213040e008c4898cbf04820cc417a85a305de03ec668812119ba109c6674cdd84820cc417a85a305de03ec6688121113a336e57e84ae99a3050c08a8cd119af13ac23d4cd18286090419882f5273e0524667c40307be330a489c241066208cc01182f7199e1ce4000850d04820cc417b82f504660bbc48993c105ee0d2c37b84e9039a124421849138242) (ReplayFast.packedGroup 6 0x7d61118000835b239c0cf403395761a5a000c2f9000200cc10f80371f26423c13141659fee46548ce917525624ec43fd4033806606b4117961900020b740b281f4845f00cc000806f0bb608bc00082f90bb600cca66876b0a762e4466586f709d612b2127c22b1869090e36885c282cb176c01984f5000203ccacc876b0f72142457e950f139100ce0b280010066176c0fad2cb0002015c0d687b9192e09ca0b2c5db000201bc01982f918be007c0008061035a090460c824f0856139c3b587b902ca1424286853b2ac21cb412180f701de1d6c0a581bf03a61df40fa4243800206b47bd89c90486094474190a3215e3cfa273cf8104a246ca24ec89d20f910ae66c82511b710a062cc842a82cb0a042b589fc806713d42ed8c5f0bb613d424e800100da0254120876b195a1ce40198164892316745e640338066060c25a84b30922139c0a445db843e00022c3c32f05bd13d60008033035a5864ae992b7100e0d144168472893b000410f8c5f1995124644e84930e4105960d68164866b1b0cad8427398de31941c98f77048642620b2c241060e2e940b2827316910be69888000856712cc24884b484ef229c27942758a6631742e141818b8216e45e6405b830206fc08b830480431564a45400180b6008413a856f0bf600042e887b9263607dc008838d181109d602d802104c7007c2fd406580322752010c05b04ee06b42de806507960f0c0108335044d008602d81ad04ee019420083c70b7e0f0c2fa85bd068a0b74ab681f70b0e004401081cd0f222322010c1ad0482016c2de81f70026525c010827700ca10041598011068a0b742fa85bf0b0e084cab68355078e0f0c1e5870f09ea157417c838b037e125c24e848310fe2ec44ec826304ea027454d44f5835a016c2de81f70026525c008827700ca10041e183cb071a2512215c2f7047101962de8b8b0bfe144c00f82dd0cbe0194309835c884f16fc66543618bd24d1219ac05b0bea07e465581ad048216dc2008af5128a525c11c801905ee104c0e68bcd04210b3663089308043016cb22805b034a016c2df805b04ee06b4a4c8241067207ac2029689015602b42ff80ff0042030c011427784820e0402d4245837a073c07c4163880a5a24918410b846e08e40099236810f59bc63f8a6680b706b40858087066a0d1402d820b02c60b5c11392f5041a06e4122827719750a0e68d813884ef4dfcabb814317a24f02122c2410b8216e43758b331235058e0d683350482016c19781630f72091411395152a26176a122c087035a042c19a805b02c6091416e87b90416101c60483e91986050c25a8427203e0e6473b424580b6021c0d6810b02c61ee410583d707b642bc27581430bcd082e313820a82c7090419a810b035a016c37885c10b72058c00f832f04721bac37a8087068a1ee4ab689450bce1c7436583610a35058e16e8c6880b7042c043833504820ce402d82d7104a089c3dc816329962f541ae873b036e0bbc14e853b0ca211a41668d750e95058e085833500b61ee416b882504820ce4122801f044e176c1a294510cde058c45381cc848b0cd402d87b905ae090419c822705de4ad4a2884a0841738ec81a812d2ca1016e0d68087066a016c16e820a80b706b4043805b0417089c3dc95151812279c032405b821606b481d801f0482021c183820b0f72016c122840704ee575c71d894507d20f6426784f4848b021c21587b911da0914121906480b706b408587b9066a09041aa8339010e0d1485782f505ee0f5c0e6840718120fc402d81be84170cd4120801f0672021c1a287b90a6e55b45c381f70b86275c008801518ba163c498830503860a0c94283ff078e082c24186cb0bcd0a0e19a8087068a334213bc28304ee1f7c4cd862b130d209619a82d7010e305429b956d170e170c4eb84f3035a40ec62e892b0c4e575c71d862b18d51f7e141827712ae3dc44cd4627850609dcaf24065844e14dc03245878ab24c72245c09d1565082e29b89e70b86145c65c86d08217042c23283348217021c07d8403066a07ac07c80c10186168c1a281ad04821ee4085832f033e251402c87910a221bb435b86eb26a5058641283048217090419c808701f6100c3dc8335299a007c0f580f90182030c8aa8345035a0c1c0b081f726fe0054498820b18121e4435082f70d8622e41ec84cf0856122c2c385e71136042c09686268bcf32342f382431cd1189e27a8afe8b0f09041838627156630441288ce48917090418382770ad6178c5e48ce5154510ae245842b1f79122e12182512191082e64e89d7060905863dc8087066a0d142848537009a3022043c33502c209040d685872b321cec00f803d2ba60b5c113820b041a0d149478b5b010e00741e583c9263614341668339054e4d642459332859b0d1497a81b9114e07341668304810f161c19a816116b60204043931b00024c2416b8b5f044d161e19a846502c1126614d907c82c34c240b0416595422f0466a8bc482c30cd41a281ad048200f4acc81610fbe0cbc98d950b0b0e2d6c28480010032007489e8211044e0b741aa808302ca12641e485db048249ec04a8345060e30b4539848310fe1b2c7768a7089330d140418087048249ec1e98ae709d61264365902e8fbf06b40b08335263614243ef82dd11f2089a3efc1ad04824c6c2858c770a12)))) (q (q (ReplayFast.packedGroup 6 0x52ea345c3450d152bee21d8c7e8073000401c4a47853e0c021d5c3ab148d2bceab29570909f145c4274ae9a3b646f4227900a95c705eca404a9388822a4c90947758eea425a570d17b230e0e547694775a2e21dd482e45ad8b5a4b5c8d44ac3823606fa551d55928821faa2d6d1791efa46a48c78527005e16b4a2095588eff01242a3877e8517096c1454a6f938229ba18cc31917b921d643a8c2a953701bc3299045023212a253ac56f0bf6173450a8eee94e739c41578ebc94e3494453a920d0f3d017e822848f00bd1b1608c86c494df1bf4a9e86f893ff16ec83b906b098127b62bd89ff14de27b44cd4a6f98aa29ba4ffc5ff13fe1802537d4750ade423c2338a1493db07e465585bb0b6a27b463449fd95ea153c4c983888eeb096c3ba49d581ee03bc0df499ba622089a489c913039924c618f89308cfb157c2fc89c1133619f218fc31f25422d5a2eac5d5141d00ce55d80330dc607324dcc2f3054526be19d90d69337188437c49518d6e07324a2c7110df90c7e18f958492632c6c594963f14f524ae789833a886b537c21a8334882732ac20948f9a0fe0e647464323834a2aac1918ab6811f007404788ca91db0c5c55548e7886a21fa470c30b06422aa2464c8c92269232e2398ae291933ac41cb91128c2f185c579851a913b19ac2ae489b868e06fa268c4d115f5225e088811908fd21f677184b28307023c0c183ae904b1df416a4807a6820e2400884ab24dd1f7e2cc82388f63471c775839923d91d6e74890a7073242c23a5c33315f2092c63c42f5850206ac1a3871d03560bd4026472187323ad2365d0f51d460e6487646c19eae43a412990d68d7b21f400088cb1e8d179e00c9340835708e411b8511035512460008f67048e421a215cf671eb60e4c7ae442780023d9c129913887034c44194d50b01f5069618d832706522b820cecfe51bfa3f6a0b1c1a502c60e040ce41a5833a03cc1118d7c833b0694988819d0349101683f8f5b04964422120c5230a3e4422105c001254506761119644831f00043d84127800203c683d90e904963d5a075c0f101d5000600082230482000410b8221033a049c0c7826d04d617140dd92f5080a2ff20c7c241031e55b40008221033a049c248820b125509061208127031e00042958591033a33d467d86eb09e232c45fe8abf18261714202c19d024e000410b8ce927ca063c110859f0abe101cb1e840500d23b3a202c127033a09041839412834f163c942419d80020884000818f0a5609040ce8345034e16dc2f9857b096615c428d84c10dd62da41b38338834f069c2488950834f0004110819d034e4bd40dd8001042e4a4a0d3c18f292e063c00080130a5607da0cec427031d00161a280050ab212020c7c001044210140c78001042e4f940ce8579044607dc3dc8011034d106e22b8d22880b0004215819d800208840ce4273846a0bbc128cbcd05a9069e9a08272833b0004111818f003e085c13880cd27ca069c9a0819c834f000411181a6831f000411180010442063c12880010a624dfc093820b1975094600082210002069e10b85da8143113c050418f8002088c00082210002106c0c78571042e4a4c9f28059033b1ee4139418f8002088c3dc8001048208842bd8577031e0674259801f068a106c2b88273092a0d9c0e68c05067106763dc8001083615dc0fb8011033a4a649a0419d8bce09440d3418f88361014093819d000215ec0c782170482088418384b3142245744c98b8c8d47088c07d46278a56090a075c0eb0222194a093c62718be049a32fd5db13e604dc50f46518a5a1b9c2f6424d860a1af41264627844200022edd22d2635106e00083818aee4c6a093c0010446049a19bc5910836013a093c3370002049c2958381048203ec8aa8245078e176c0628c6701f2170c0ea86f10dd60ed427884cb0bda2aec60985c50c4e000429585ed0b3e157c12083072ada1944a8e941714b1194600086950abe0904183951d282e315c56e8bef09aa04b47fe4627800217a6110869a8bcf398444b8fa68bb70cdc12280fb0002049c29583810482176c27a85730d121b4428d88e1182513d629584f48bb70e0409383370002176c2b98c1901f60914ab68c0d078e00042958403078629bc60988a10b1a26e41bf84828bb70e0419b82450002049c295824109eb2afc4f386eb0bd90cde093800102c314ac98d41278002088c27a8491024e000412080fb080605842bc8221042e29ac83c87170e221474198823305de2ba434d861f095e115c21284551c9505861c0849101f6000427a8403048a45542d182410442085c72084050af215cc19b87110662177c477859502c11016202800089eb12440938001096610161108cbe83eb1c5c34d41278002088c1208001070207d40938491048a0cdc19887110d2a1a3c25586630af2085c691840520f21474177861f091e09ca202d37f168e32ea0fac0010446049c0008579092203ec2d184030d465a949a04127892207d420284b503ea168c0008381177e0884298857d16d2153c0938272880b0e0400085a308090cde2bc86890ae60eec2d9833709cf1af43608bce89234ffc000442b8af24c6a202c4050a6215f2202c54f15e50d9e1a381cd06ce26ba1c0c24107021014000857b003e17f217cc70f092109ce24f8251045f45fc76b83952315) (q (ReplayFast.packedGroup 6 0x104c2ef49ada0d61bea4bed35b12b633941cc9049032a3eea4adcee723860e648f448f39b42256c22488f292b7256c90d4943935a404249ac3b51d2d24ce38787171225245e30e95651115241638787170e36244a44dc89b054923ce21f920a9163019c58b8a111411220e482920f207a110c81146bb9e5622c48fd83972449133635d84cc91033b7c1cc91d0888b331c22289431f49209e5848995169520860008f568f8f036c55647c1803653b23bacf5d0e8b0e5472a46db806200ac7374639a0d61be2044c0890e8917de00a8fc6835b599c0d645afa57a3df22d6cebf1d563aba2d5c3991ffd037606e82268b37198431c457198ee127e85783d881bb15ec06e416180020582207cf67073239521b3c5ab10b90ade125907e82c33f9c7e4824b1e5d037611380dd0bf20584441855f02c6465c259899321be00044c1893b081e25ca0b0c16101b90a067ab907b048e435a06ec0dd044d09fe32c8826847f1f04440895e845f32d47f88c25200503762af823f02c6176c3ba85f7045e0c1c13f922d0ae20a0425a84b30876264c48181630bc210043e388f301ba3b246518e57104200bc6eb859b0b0a3a3a06ec0dd00d2282c50d86db141d0a060b18ed122f2438c7be839501b610048c289fd120509fe11787750bee176c00090e31ace12cc2d7827e845f176c23c8571245a1dd42fb855f047e058c2f085ad14de12d4259843b13261f1c49983d9045e0d9c99e890311e6127c140942f056e036c75c8ec726b6245c7474903920624ea499c43b02c617841d985d5120601a441088f292072c3c4c148219d92395c7ca8ecc8f8f3a8468f8069185516b623c8ed12352438c7be916701b616b454a83b323491dd62ed855f02c6220c3ba800121bd1dd64c1893b07b6133c41386570cb225f44c98972845f195424a822f19522b8436c8b570f8e2dda2d7d3e51592235211fc23f14be249224fc281093e3b2482e8935212d127e69d8d1d0fda1614426909f0b5e4292140ce571eea3d140158d16847f34b460184b3096a10ec2fb92f503764a4c1ac83450bc2176c13f922d0ae24dfc140823f215e0ecc002851b0afe2ebc24a849f045e347476480db0ee908fe94c84b5087612cc69685f725ea06ec94981b906b20d142f083d92a7a115411f849f2bf208bc4108b690afe347482e917122ee45cc0f78902847f4d0424a80470032073411f89331d9245fc82e90971eea24d606d828a92670d7c3198d2b126a40048d090a311e604244994935926a375a695cf832ac63de2140d0d921d23d5c5d28d1d2ac634aa13fc001024e0a0413f88d498074bd40dd92931da2438c00081630bc2219c7be80db0b5a25bc8578c029a5b17f401c90de9a57161486e90af20f5349e247889d2345141e2a385069a3f22a44bb4d1d805e375a68bc5851bad345635c83309a270ab41588fea817b079c05e45aba58616aa2cdc59b012225b44894c838c7e191c28d46c1a18e320c85c42d395ea0b4a23cc0010d8111de23c84769a230e3c52a94aa8e271c4c67f4d0d839a13c42ef48839106437a685c4f10a350b4e4c983891c9e155c16946398cc60e3a107c20f004518ce01580311cd9140631c85010c65340e6818ab89a13189441e4d078302138a681c5b9239533fe34183bb0ab2431267cc00106364db267bc5c9114533c600090e299df0314b334ced87d23c02675c117054d307e15292dd183d33a66ba83f689a3137426d84d099cf22a45a94bc58a2e2f125b2c4eb07b52bbe393854285e30b1c17881be864b2bbc5b28b4d064a2a12672cce51f3e066479a4ce5833606548104ce38dc6246a66fc03914d52b0e67a84e3268d0be638b82f8952714249c84a719fae43e415790cc8f3f3f741589124822f045c561444d94e21e7c2268a9299bb199434b4cd5ab1e2822668c07b289e4fe2667c5330da21b8c2e14ccb8bc6486265fc6e50d6e22e41ec4cbb9fb210f47ef4cb99fca44ec15790d49963498c309889b8236045c44d82a2995b0f645d783ae993b3f5487582af219532463788358991b18f450a84ec98d70d1401c8c6a91df23bc2ac4baf8b262eba643cdd31fc105c609681708b2f164c2cb836c974b2e94018802f1e5d31fe7ad910920fe26f62c289bc8f4b1a4c3d24c6f82e2078c9ca432d865a0c845f94c6b89c64c32633c5990b2a29da30bd3ed0c2d319656b943d152d246e1a4891a98c347547d78195206131769db933d1add213e288850b109d31561ef83412a3d2a5636c819b152930f60e68a6b047d30b690b9043089e495a615c8a9141d306602b92c4982b1c3c34b4c05980a547a606c4210a35187e38b87110c3e35d2604d0f91fae113c8764c0596f20f7a5fed0f104a63d8a4adc43d249d1096212895a97ab43ac7ea844f21b12f46a7386350c0a43425e4d133220611248964bc58a1a170a5dacd7507f92ec628e8270974b3d6c0168fd8897700bc25d48e78876239a5c6d0f122660ac47f040a7a9fa029c5c5c07b2101010e2e0804296bf0ab48c44b4983c63dba5a3c00118790a26000828891c3000494a431f91c248fa0d2c1a5063d238618d88e096671cbcad94a5f8002297a09dc02f027526e6000958c8c3700046a040df8002037a147c001051d061630d89b882ef1afc0bb40c981920612366c72d26bd05760ae86cc882707e42094aff8e56) (ReplayFast.packedGroup 6 0x9ec58642c99bee29ac37f82df01f6348c2d19155080613a435586710216325c9a382c90c3a129443f838b1bba22ea338d33f0ce2300c47646718d7a245c47387e68c2b06843388c151a461a5c33180fb08061852338c16301f6348c338853703ee005400883c70342455436192db1a921a342e1824310d60ce416687988d1b07ac8aa85a31c061bac34646c386761bac201868c8ce3068469185a322aa084c33881eb05ae03e470180c10d860f6479087df10da000401f86291a851f7e89e88b90ded1b0e0f580f9018645542d18e030fbe0ce427686c30d191f7e0f580f9018645542d18e030dda1a363c88f008ce30c1c69186711e4221b40008ddd1bfa30ec776467185be168c1988c27067603ec691840309d219c416a8ae7053a00e442088f68ce319bc30ac4ff1e01113624d85570c2a19c20d0c0fb1a4645540b184b5299a1a340d085370da207dc2e18011002a100c1e383b5279e1f7c37d91bf0d7211343f38a2d1217000436547df8dd6138c3c88445807223da0d0c4b50d1a0b6ca668d230426068422286ff06461b2c000895b09b61f9a222c0fb095e100ca668d23099e304466b848f088a35b41919368888b45540b180d50d8e37dc37c934714d61f7c35e87e7115e242c44184451bda0e646d64c119a46168c25492dd1baa348c8aa86c71bee4d1c535810b1821068625a94cd1a46058c18384af06760cc435c836d0dee00e426788f7091e22bc0d093fc888b0354222890b1106009c1cc8dbb1bf2503446f8fce982303546084dfd82c649226fcd3691ba528863478a209bef1c4437c4daf9b5e489a6f7c2ef196937b600087048e871d0c8774de78e3a0e3a1c8ca4d29aa0e426f1c5851aa1378618c8ad49bbf23dc6148ad50d760ccc0ca86e105622a4413d8aaa982330a4199802d1821377600087e692f325e45454dd9863a2c7a6eac32315a9371e31492091651136e26e84db151d1f363e68b609b8b23b458f8a7b26fa2c6a68acbc30a3e14949124b4b8dee345437f4b3f96962a0c1868b3e9b87023417d864519d5370648284a89b7b2f0c6ddcdbb244a14949114dbb8a3e36ea6dcce9d1e1636e47454da99b52471a6ddc521244d332e66592169b73151c7af477f9f8a1dfc8114db19fca0e647354dad9b5a36bc15890231f9e39c43bf8fc49b5f41d49128efd0efe42fa6d6d40d0562489a6a8c5251aa136a68e28edb20c61dfc8534da78c8627326d1c90129da21b25a3d2c511ed1b063608f071d0e3c7478f825b168d368690b86c11dea48643bf906e88bb117467a4d9f91522a026cdc89502ad333e59e8313150126f61998c29005a26f2608cc790d76149460849bd8e962be419989bd18f1304663c833311be2be24bec32d12fa29ea5c4c70f199d24c649888ec8d7f2e24608827b17e508f6a6f933d047a1afc2624d93867636461988d8d89d6362635c86f6891b07a42464d7b8e4e13f26bccbc51c410996978826492ff00044bf4d719ae2260a6bbc5b9122535ce01c96190696073246bc8d7141535c6000945716e535b619d83231ba61e7a246c1e709190c8e0d283229ad30004a9c4b319662284a336c449087a44aa30cc66d0c31355e50a8abb0c31353e8788fe10556434a5b4d01116d247aa221d127088644da5afd22b1e1e0e5c922424984922d7a4a8c34512a13536197954a84d31654134451580ae1452497c347125d07f615781fc80bf004402f418b81ea062a049c06f01251dfe2f1877e900f153c4034b6380023a22268c4d12ad11d8e5578beb06421d8a01fc001007e58045b14d49a8121e5c67a4d439652285e50b8a1c9a8302f443d4d3580022c544c2827d16e92dde73a886a85030004140419b9a5e066c0cc8f3093df09c44f781c3268d2b2e4f38bc5002d24c6193831f06222b2a196cb2909be29ea191c931065a0c8a50bca1716ed31860008a7904fa2a2a615cc2b18c134ce0008ec316490cb619689309a5f3fbc8b481971ee534b6b078b529a572a0454584bf12a911762c8845d28112f7601c826d2c3102f60f180bc82370a94151811b267d2cc6598962f16c523b618f8bdd11da2c6a519c001146509a61349666937f09f44df4d1fa1ae43ac15690ca99cb46ac8b382b11ff5331e86b90eb05623f5265ac117054120661428818985730ac7724ca39bce4702642d117072644ea3d6c9330f5929566ed83ba881f103c7ad427f8ad609fa3c1ca3d127e09f450f47758eea3d6a21cc47b0f0610e20add3b702b5278e52a80cd01a20e2a135c9e32269056e1358af50a12056a57fc56b15fd30ae0cc819b1e6d309637185ec8f071e0c2414bcd979a0a74b1c93469797077427e4a35979658bc51a4c039e42300c15882af2291300e7f682ad201d2da6157914a8cf71cb433d494994ce25241428a52964f120c23d8b0f822a4cb24f4c43b02862c9a21fd101221610fc882444193c211044f44ae18412099c55c47a998021ea45f540cf819e0842501c8ef0c9d2216a2892ab2a2921d6172827b1702287c5bd937915211e7e8029013073239ba0d0d41703411d8ea0b8bea84d74edc57a8885140609aa0a2c041028912f63cf90ee821f55dc996810f05a90c6618c8763097a21d218cc4bd06321d8a564c72d0e4e1cc464249fd93fa073254ac0cb213524b6368892d039929be48284a4922f293448b92aa93fb))) (q (ReplayFast.packedGroup 6 0x7ac07c80c701824554020811303ee0cd41828509117201340768f0085ab1c8488441d3897634ea076c46b08de0f6201dc03f05be084c003916f01f6100c2d1957712d629341c884a0800f00fc01d800703d6074c076916f03ee14246508e12800f00fc01d816309060dac003814305be084c8b781f705aa1c3c38b93c114d60cec19186cb0e8600046f68121051e0cac5ba4483807e03d601d80ed01ea074a23fcce70ad6068223ac5990475113601c8a6b1bd910d60b18121025a0a3a216c73116e50fae2c18d50807f088401f430b8e160fca162c6eb1aed0b062a988c083d3078c0f48a36856f0b1444d42b3858e370c0df41a191522d520c5cb1516ae09ec5ba415791522c6a01fc0c32a1600fa02fcb3f00be2b341858ad680bf0c5c1908c2e807f00fc986805e82770c4c18e8b3c80bf00fc061803d0426017c3dc81f70a1604ec63b8a6b00720ada09dd079056e0c8c0b180010e0a0a3c3cf812d024300044bc8a8080bf017c01f89cc81ff0c7c4988ccf11d9017e01f930d01fe00fc10981210f720c8c02f412181fe00fc061803d042637dc53587b903ee142c63b8105267e37dc535816300be1b8447681210979017e574805e824321d43ae40ff807e084c691813b0dfe0c8c02f82c11286000426d405f83161b2a01fc0c3007a4c240ab8121007e017c2418481067607aca65849d01fd017e01f836b020a04840ab80c32636142c984803d067607ac97c80ff035a380c83e808306720f4c1d78435085a537a01fc12102ae030c984803d042603b407a803f0906120408c833b299603b4055805e807f030c07a815726120ceca6582d7096a21b498480011a863c84314803e8317058c252412182ae030c98d850b0a124c2401e8163067607aca6582d7079204141b592f901fe06b4701907d07d6062c340836b020a0ce422a81208317030c19d81eb007a03fc83e94cb077a4c24340818b0671048609082f3039a24bc24a8e12831713b4258842d16d5055e061931b0a1a142c984821303424d646aa8a6b18ee0acc241848102ae113202fc02300be12ca0abc0ed01ea046423f8475065e25440c5849302ad11fe2558d9a85670684061930905661136082836b089a07ac0418e030fbe0f4a159c0c32636142c10981a11aaa29ac63b93590a1a4c2407680f505661a5c23a82d712a21b1443f803f10d911d616f84750382209223acac7058e24aa159c0c3034203d4159844d9b120cc20d0c4eb01864c2409d86810276030c98481a08567532c25a41a18dda12d41b6803911f504ee1e480c381f604ec1e1813b0a6e068407d8163018621ac4eb83c709060db41598242818704ec0d080c30c2a120c2408e3502c614dc5bb80fb0426100c2dc844d14aa157460684b2889b123c23a413b8f7204ea206d1e523ce478c2f186d3081904ee061930d02750bd66d88fd882770684061813b139a0ade19186ca8277030c98680fb0806030c0d089cd056e120c24083d90876084c17a832302750bd61098cdf05e904ee00080d51b521e7c4be85d514ca04b43d8813b0eb50bd61ef8c052c0e0b6c96e42b78342030c4e682b70f310b26180870f182a566a15bc0fb0766030c0d089cd0876084c06a84550646000453687b1147e345415b91c9238a418c8dd85e30a0d0ade36d8cd111010a3e00081632c2d030e0d080fb22aa030c29b87b9078e07dc241848100220a3c20182b703d6532c3f342b786761bac3c888f6851f14dc0fb80150026058c1e387b9042600e45359497051e07aca6582b318d6090a147c33b1a0e306a061c7b9018505a6292851f2275030e0d082130d1a0b5c0b481eb299611fc96e8483099e03e406180c101f60ecc780844d258a30f443680d50002368413f86c10732456a0b4c68d03d60b5ca6581a1042605a424080f9018245542d18e032c0e0acc656416983d6532c48b80f9018645542d18e0325b60d3421d80fb01aa133c22a84b307660ce41708169071a0bd466b85090a7e07dc012828f056e2f0c1b887f30eb20b243bf840e859323841cc820a856f3d6c88482b718fd0a3e06a80011a8609fc1648bc306e21fcc3ac87b5051e18941cc85e3121a36e2312cb710146548c03d90c2859300046dd82c90c4a36ba13fc16300ce2c9458b827f14111896157862521223d7c8a8416985c212142d180d509521954387816905de26f20b4c2e101f2168c8aa8121060a41f40d680250afe05a447b46bb9d4a0e5c87d416981aa000463c86bb18520ccc0b492b11a3a1fa43f985e3101e1d643fd9559247505a6614800102d229cc66a41698002058c4ad82af0ece019c59281692b75256e8a7839722a5245e0f580f9018245542d18e0311cf13ac420c7df19851a36346833a8fcf12cc3e6c48f11ed1dfe051952317150b261648e708d1b36440d0461589d60682164cfcf0efe40920d0c615261a348c164853703ee004c008861503424554109868d182a3bbc53594970606058c34b86630cc20e3c6ef468d9a460b2429b81f7002618540d0821305be1a343ccc3230d551a3634686c3a92e16446cc8a6b179a1472346d155267e3c84355934b11da18b451642c98c2a4c3430a81a11a46084c0b182c9182a3bbc37c8a6b064627a4365867180021f3230ec3190d550b2630a81a11a46084c0b182c9064627a436584a5800200e45a68b6114d6) (q (ReplayFast.packedGroup 6 0x131e4d889dd17b60c1218fc52d0d1e11a418f8648897b01ec9f19441181512c668985192005129e6fb85fa893b15cc2bc8638889b58cca58431f8dca0c7a1b5c22106d5110e2ba89d2887f019c627813314b5104637b84110d6a1acc5e7442da8823c6a20ac43f0cda110a208cb910ded1036169952686f71a4ca4a436d83b202749cc43538a5a1b8c2da85f3063f156468542eb86ca10420afc17d26d504f601c94e52c3104d68728fd51eae4364865879b21d500ce4f8803314f5039e33294528067039c0148a8f0e4e00cc545949d10761f94419886f29422a04a668a8d023b15ac42140e783c625540198a8b00522a3c393949d106a49ac034849d01ce0a1409a8a8081cf25540148a8f014b01a401fc727108e06cc073403380662a340528a8702c625540148a8f081a00fca72866305b613cc4c98e930c1e08348d140a580522a3c39381e309fa20cc3b98163094a2552019c16312aa00a45478033150e1c9c0f184fd094e20ca019c16312aa00a454780330cde00feb438a7c806700a40198a810646505a019c40d068a0734350867300522a3c39381e309fa20bc3e7837b14220d6497a8a7d060e06e40af92b5132622444538291091208345428a7f23464b9c2fd929915124d0417593b2805300a401f8a8c805302940148a810066533432184bb12aa1cec545943914f900fe2068029150202943b68a8b06f619cc62f803f12a902960148a810066078c2af811d027a2a3439694b1106620d4437926b014a29f4232880d12aa10b453c413d868a10342bc85731a060eea08ec11d151a533425d8955151631843988135901a212c53e411d94f6157c1a281e3081a0dec7c58c5f14fa059c4aa880d150e318495a89930cde27042bb8489082900a61a98a8d0e6a00cc21d86c703c6215ca0b88330f9221bc09a8a87063e29f40a88f43023a1fe45999637274600a42908607020e04f218fc40d0cde13bc18f413590ae20cca0b873503c6054c32b8c931132059c81c92011c0204d21a9c0330c860d4c55a8a8706da29f433282db0d310db639a8857282e480441987c91a7e4f2a1a9c735069a10342bc85730af641ac5458d2b293a2af42798833024229f43e4834b018a054458083ba806712c425e8d2b096212f4540885710761f9439a8955081a1134546803306a629e2019c57b069653944f685b50b7600cc1b694170d720c7a226c4b1150a12f4540885710761f94419886f0e6a255420692e922ba38cc1a98307150e29e41a584c70b6a16ec4ff893304121132263ca5f0cfa4b0225ec4b112aa078c03484bd15162a6441988350ee649ac24e880d27ba29f224eca7918c24e8201fca8d007e12744068a78897b31640a184bb151a12d41bd8ffa89770b744f644b1950a058c5458731293a20cc43784b109762a342b580a508ca29f225dca85299a12c60b18a8b0e625274419877315022af40b1840d024229ac1028a7d02a22d2453d44a78ee612960a98a9e893b02dc2e4827d118511362778ad2881b27c401c849d12aa11340348a8b0ba210345418aef151d127601c849d151a53346cf449d807221c4540837b18bd113639880390b8a2a644178835100a49ac42d85ef089a29e42ee8a830a86120e1cb8d58889b078c216c0b70be1103601c85d10b9a173c541840d151a285401c857b2c9a367a206c16312aa1cb4034854286f70b5cb2489f084ff0184000837b05ae09fc0b18ac9081a286c4f882cf143910360f18c6f09f204b44198a8d0ff229f21bdc219007229ac000806102c617544ce837b086a31ba1fdc6b102c6000401c85d514d6267427c88330ee652a40a88b05165a09ec59b42a388b6050a003c345299a193400342a185420a8c00e864487232ebc686437b86f6055a060c0c1095d0dee0b1844c86d7085c11180dc86331b642d842fd863233ec17e82c509c60dac2c894972cce00643d683fe86d7278c6b743198bba564412e42fd8b220fec67a40c9855e1e3a061c5370442087c10993e5019233d43dc81f7002600546cc80c306d60c641a582fc86d74f944f78319807222fa064c213252606ec1ad859115a6174c10f82210a6e0d2c3dc81f7002a032417e89ef0646008434986aa81930c6429b81f7002a084c2c88ad30ba6542c10f82210696032417ec2fd059a0732064c7b904264a4c0dd835b2ada2b4c2e9821f044227bc5bc8323078e242c4be94b516d1030e29b8cf504260cd435c80c92a16084c10f82212ada164429b834b01864b6c361868705bd0cd69f284068633088465e42c9891e22720d6c387094d00fe4f88a7d276a2a3201dc03b0442044c07d8007007e050c0d689cd02265334109957722aa168c18c939f07820b2430e43198806001c01f814312d64cb40ae838b022a044cabb8213035a27345cd94cd06320ec45938597075e537c6f043198b4645540a189cd02c603b426382c90632478420688fe835b001ca66803f1b26050a089c007299a00fc07a81431b26273419181130d2a474a089d16f11d103060628a6b06f62ec2003c221000d017e396842c809b1b84287805e807755b401f4007807e55b401f803b000e07ac07c80c7009a030425a916f1e01013601d804d261903065728058809b001c01d81eb25b600fc02685a3035a142c9bf404d8076001c0f580f9018e030401f916f009a239c19c404d85ae) (ReplayFast.packedGroup 6 0x12846c18d6b1b0e35941108d1f04611286a828cab068e0d2c1a2825b16122c1c58a830f09410aaea828cab068e0d2c29782211b06373468c825b09ae025464582ab1b2d14bea828cab1ace096c26b809519163674655825b068e0d2c6828d8b05570aac34644d7800254141a3834b068a2c245838033061a12866e682c3085b0d2c1a2836b2c310fee1108d6686f7149c125842d1be10b0e1118244836b193c1b48a7681930ac4064410188d20dea064c6d7156d0286227803106be181c08383fb1a76028403e86cf0d921fa43f781d7031a040442a87a10192539c0a88c070cb21f4c3eb87d10f9206d438682c300ea16040fe429584a6160c03d927d28820a52219c00121e910be2f180db154510961fd85051aa10fee2928637271a34ea118c6d50a4a161443b884924fe040430382308703160caac875910a61cf480583c120210cde21d9271115d0ca62928aa285ff146c83586d10df903ae0e280ea859b0d9431140f5838a03d215fc5270fd5057e26b815e80b70d1c02d423b8a2608ea14fc52f100d0a3619782be835b19ac0d6400d82c60032139c52d19fd099e38b82cc84af1b8c65f423b8a1a1092119c52d0e25083e2998ce28337285437b41818c861bda082c6150bfd030e7d680db11550226044823a810b274c37b863f136501361dc88d2801b4c44006401d807222ea006c04d0b2233bc04280c319f6041406081b9067625ec2e086eb0302526411d800d01f6004c00c801d08060f0c14687910c2e10cc47986711b450606042859119de030c06081b90676170419881811376099c1394181810a1644677804d01860cec2e08cfb020a00ec19b8181243e29aa0c0c04d0b2233bc04280c3067617040828cfb00760cdc19882ef12f607e4133820910b2542c89080410f722c9c09a88f300022cc2061c1eb018102165c385c108ba1644677808519f60134082803b01862b842e080c303f2542c890804101f60f1c672819a818729ac1138329078e2dda042cb870b8204142c880c1036e021407d83c716ee26ec17f40858302170467d81052932298c04280ad11ba2b0c14d820e818336d407c404d87022e1c988804d08ba03141a58591078600e413885c10806095c5608af509c6030c2d6404da62203040268b8708ba03141a5810525b6168c01d853707860f1c201829f044e29ac576937f04660bbc09a429f869616441048ae115ea005c25a84b308423702119c3c7066239d20fdc48f13c503061e5804daa1611742cf939b0d62030411993ad009a0cc487740c188ba2e1c08285c101f6194c6cc806d00de07ec9c380c50696164412b83fb1616263457086ed053e10bc06043fb8d720d2c2ee855b09c6291c00b427f800252d410c806104fe533416d83fa8337019c0cd89f5154e4a44559419b833634bc7bf81951ff911762c882ff8476004c8904257920a2aec259416b8a1e2fa2082c10500de3e4a082cb870dc604142c88cfb09e228541a94105820a05ac29985910186095a082c53319ea05ac22e84a107965264531810505fe147222ec53319ea33ec2ac80430b22338c0b58a6b08ba08ec00e82a4894303ec1e1853319ea1b6c3718cfb0b221c142ac81cd122627742ab84a08e0b00e449246ed818a2ec236dc5330b221b8c6ab82568bbf162c2ef46d9a596089a2add3e50ab6527a362d06b04011b0e1f48e828d831b1480186c11cfe409c11086c28d8b400c11086c50d8239fa362cfe90db21b147a046d9a09e1b6482883c3206d1b662f1851f01b6009c0008aa3205a0ec481b46c5878a40da361c399209d1b0610f90028d7f0ecc6b746a186d61802344c5d109451a1e38f85fe8d0317fc2e888be8bcf179c4b644c1a56a2f6c4c944958a6601742ad838f092a0e34a8b86d10a36183c30984c10bba1e4a054c471015115ee2bd8573135a18a2311c1f32a650f46b0c88f6877b149c41f42ad94764c72124cadd1032257a0e2c681049207142358296838b0924483942f0e2a07141de83d10df24c4a124c0950d0e322c1128623285e0d2c1a28d250d020ab4b0c87150df60d1c1a58d871aca35fc6a28d6b08921b5c1718249138e310c5ec8b9c855b1a0469280950d0e322c311942f0d124ffc38a86fb068e1a846c38d651a8a35ac15686d72a011a8611286a11b2e362c1cc821f193d1a0604a868719161a02350c2250e2a1bec35f86a10dae1b64ab68e4c8d7f37346ce8399043e329a350c34b068a1a846b082ad0d7d1a8665583470696096c1718b9c8d131a1c11293ff0d111a361718b7a8d1338f41cc8cc101e63872343c67d078a3862311c71f1a721c7c311836a8d0334940e28345125519f623781428cdb0664225807d806201f21a9c53306a63092314c52b13ce18a42be46278cea14b430882ec8be71c7c38b85f30c4d0ca611183288c933f84225912c8c8b433c7ec82af221518e69b689ca87ef1fac03d950284d30fdc13483f88c531a243134447a422489c2239024851b0a3461042cb822e0b2c4b3802280cb019404442d985b237a2312c6051a1d1876b208e830d0118563dc836a85a32f6c16845d3a73e0f622ddc54f0b6b14b4a9f45b1832a00ca2bbc6f104e9154e29989d710d629dc13a453f8cca1a62290d1450a4208848af4521843e3b141cc87b922ad146610f803a8a0f244c6f344ef962e2ca44b896871411))))) (q (q (q (ReplayFast.packedGroup 6 0x2c320b3c465176e2ee4003899103ce28a425a806907360ddc0b38e2d17664bc45c74167800e26442b581e702cd119620085d1020908b64da90e2800f001ca0b822d06423762116c03306362aba07cc80109e1001e07c800717722e041168a5308ca15a207cd4cd0459001e11680f917ee001c62f40f998be4c3419780c503d6087c07c8213281d175e25a8fe0845b2e841168b4d189e058c6268a530002078c185422d82c631345f58a53169a000456c81431ba60c9c116833b06621ae439881d71072305c33284f30c3217142eb88c7142a16a616d855f0d3115761898ae28aab00042d4893c853b51142ae82fe84df00e41379618849b246c2ff8555126e147414e824c8d0f036c43c42e982f60ba212fc03303b607644bb41b5934a30045f5825f17e9027e04f81b485ff027c17f467b813e1a22032c09f00c90b2e04f82ca811f027c0474629813e18a2335c09f0d890d4e04f83528af7027c2bd4519813e1462283c09f0a0d0c7e04f831e858b027c162403b813e00ea089c09f0225194604f8de68567027c15942f1813e0bc231bc09f1405188e04f8dee8c2f027c65a4609813e1eb22ffc09f13f917f604f892c84e7027c1394361813e0d822f8c09f19d508ce04f82328bdb027c44b4117813e045a121c09f0485165e04f85968b67027c5c44581813e319a2b6c09f175d156e04f88ee89c7027c2714559813e2a6a2abc09f13a9154e04f88ca8a5f027c5734523813e1942010c09f0041099e04f826689eb027c27a4515813e1e4227fc09f14ed13c604f8ab889b7027c60944d7813e145201ac09f0069134604f871c897b027c38144a3813e1b42250c09f0b65067e04f819e893f027c3044489813e17b2041c09f010511ce04f855888cf027c27f4461813e13c2216c09f0945109604f84888233027c08c43fb813e11ca1f0c09f07c10eee04f83ba86ff027c1bf4201813e0802088c09f0221073604f81cc837f027c0df43e3813e1bdc2338c82874b0e4427686ac8723134426a84dd09be31ca118c44b04610e0650d856b14310dd6a79849e86970c4c0e5434983be17c208dc11b06e90d1e40d86bd0065010e04f8042868b0e9c6b7433d813e0e42185c8c50ad60c2a148c29106b90c3e2b5844c85cb027c2788413044d0b8e58f82c389ba00ca155c33d16f90a5e1d983fe85170af496e426985621b542124225813e14ac34185730da2285412141cfa93e42bc13441cba016072c80282252026088c7378fd70002073c80a83c507823ccc1d88d232022036c01390090b060e04aac86c10ea211849408cb7201908967eb82252015091623086c0844b072c8028225078a3cca112c2251cde073c80a851f0002072c8028027076210bc8044225839e40542f1851f0002072c802853d07620f141e090091e66160c3f5807b10924a041d28d63198a403a004d27f0f1600220e5c2251cde072c8098393200e00dc02b822d00e1072e11281ca84631124360422d9fae00e400081cf202a1ee48028527201603541168e6f044603cc10a90131e6629ac7e185e3005e0a2c5518fcd215e4022116c7b9200a08961cc901304423fba0e7c1cf078e402a0e7c1cf0786402a0e7d00b039e16fc7eb8039200a404400085f908020f2c1da90131e6640242918393296a136c9fc9007096e4fbc3f48af525022fe4a838fcc839f402c0e7900520223f5c00083cb076a101c799900907ba01ec019822509aa0e82112d00900f63f5c000880325021d643f482a90cfe39bc46886c0839f027c80290111fae000406a800d1f9a402c1e583b51e66402401795230ea21d6493f92810fe61edca83867f04b612dc6b186c11f86184402194b48397088c7374089813e02220e2c09f0aa506f634886748357027c28c8226827b01ec2c1945c81fb0d8c03d87d881830ec41ff409f8f72027c6b3821f013e030411283991935027e38f80c10abe027c04a81c501fa542c2fd821f191608941a583451bda56641cc8c9f191e0abc66640fd813e03042af87150e3e1c6c1a280fd1ae617ec1e5868681fb027c060855f195607e411380f31b55027e0608225068e0d2c04f813d037a03f41c98403035636920dec34b013e33ec38f80c10abe17ec1a29618832b196433d413d843e0d241a282df06960d1c04f951f018232ac0008547044a148c3398cfb0732332465985e3057e0f8c2b6409f837a058c06a813d044a351c66c802f2a0a336403c8cab04b600041a3834b068a36740ca8cd31b1608b4171879d172e2dec3ab831d013d06566ce8cd9068e0d2c1a28d05032a1b8454b82e5152106f609e81bd018208941c992cb00ae36920dec0c10abe4d84655413d8182089410f813d0732325209eccab04b60fec060855f044a541410f8df2818354141128715068e1c7c38d834b068a03041558001027a37346ae951f1c1e3494679802f281239142fd8527037a35cc06a828f048a2a8c0a888e2827b000409e8d4b085a088c65282c3038a0f2467e80330332356a09ec34b068a072c1a3871f0e36547ca048d250586586409e85fd08020f640d595f9052d06f6129834706920d145958b2d061a0c3c25e40c1855632ac1a3834b068a000412d8bbd046254146e68dd1039e06f4216822301810fee000834706960d145de42ab87f6360a118c2292a0a1c542cf82ab038a1af4a178cd30df2) (q (ReplayFast.packedGroup 6 0x88c6918e6d05521d443ac928110a632dc39e82451ff10c0e18f8ff68593009c217422f8592060e7f88183262239b41cc8fff042e08c4798800103064c447368ff11fee0ed47fa807b05521d4c3a687510f1649fc06d83991ffe1d54017835f1f8207bc02483030e7e01ac7e5814d001a0cf20c1cff104620f6479883191ffe060c73680db1cda14c48008ff11ffa3fdc1ca8ff31ff6153c52283e905f2179c06e81870d8208bc2be820109561b4c208800b13bd060e0c1831984623cc47fb855f0732040e0818e6c85930f0c7fb42319fee0f2c7fd83611fe23ff48008ff71faa00041db8ff506d208c42c18ff10a4e4a2418c86d31fde0bec360423190a21fc41118e6d0c6621741ca823105923fca1b4cff71ffe0e6473680f3072629747f94361878a3fda19ece1100020cf42df8980867b18545c342c98a9e0be20c1c2231ffd040e18f8ff1005e40047ff8215006e3f5400085e307263fec7f9805718320cf41d983e90d863ff41c585110592121424b81831ff2155c21e92b71a76375c01187e90a0a040c698433d863e3fc47ff9001005e3f542f183931fe63064000851f1fea059c55183dd01aa17ec203431f9ffe40041d883c11fea3ff42c18d231faa186c4249281196e3fe422b8ffa86070004abd825b2c050bee34782f90c2a148c54942f98c2a16d200dc54f0876243c247870b00350b1e0a186c0856f13ac25a401ba9de123c00d8360849b101c57a824c841b264c10684c08567113c883429f82a6590a14dc6e5039908b60eb964e810b18542df85fb075a0212098c6150c0103e62e085b901f1044e00693de81eb000434340f18d7e101a069c3951fb5002e10b800b01a6088c1e581130bb5002e0b1800b0a624b1a005c131080603d434a8c5f01a6002c2a587110e2e088c0b1822d007243ac7ab8ea121b2009c07883b3067a439412c8449000e12ac38588d481e3436406a83d921ba4e7c7ab807b21d63f5414a844f2562435c3f98759014603c4ace8d93193a1d8a116c13101ea1a5401c90e88263100c0b1854b001a177c10b907881eb088c069803b03e9034e11685930b16034c07a84770285034e0b181bd0e2e19d44da8223001614b411680d329ba317c1918d01007243c2069c58b0b26317c06983d90bb600e45ae890081a71f542ca858b07921bcc8aa8bfb026200e40698d4f1b8908b611181630cea14b42a5851b0c2208b41d983c922aa1334646422d8a96088c0b186750a5a002c4da95990a36184450a863d0e2245542d184c914de1c2c1d2400b8072058c00581bd0459002e1e183b10072100c38b81630cba088c01d869b07820a7c6918217083610ec0054283892612ba133c52f082109963249102849b19e406e41bf80a20ffa0cfc61502c61b5c36c4181930605be0b78972827712343af411f876245e2080c68f136a2efc51d831e818b14a448e40ad8c8218ec28e84f2813f206442240898a76022430986b901590226044821f2461022608f801d0c261bf43bc801d023e031437e8221020202240db81b90aae184c32185811a46027c78040c5811206dc00e86130189047e04481b7003a184c371800d060602b668d82a68113007430980890dc6003405680c586061e0415340ad801a070c2f88c7d1b6a4552044c613003a022465885f1058e1ae40df82fb18fa4c6c8aa408983860074044933f050502260e487b90c26031400e930d215e02242c082df023e02b43098cc30c9d04c698d86bc818b1bb406282b6823f0b1c0cf84990565034e57880332d26371409d81ca803b007432086e712ca13cc3098d750de61bc40c080d31a4600e40fb876b05b6004416982651b4500764b2853b0f720074373891b0c26193c382811f01a61bcc378877b05de0a6c17c937f0755007608f80d30dce184c3dc853b05da12246ba84670039047e337870501a64bc4955888b0de6184c08f8131086e4fbc4a5864f0a7200e4313886c8263034c30986e725e219bc38286471aea0e6c28a40d3ab321efc069816312ca1bcc37886e70c260f6c20183d9049a190433284f30d1e1a4c67081310ada17fc4c9424d92ca184c25984b50cde20ac32387050ada0da2069c6130de23e4c00a8c330026004437995990f720f644b286e70a761dac1d4836b03da034c347848881a704e4309877d0dce099c382856d049a147411380d305e10dae1b589b2875335d41d4891a8e1b49b454c470b87de0e22382c6e703991c0e1858b548db718542fd42e3a25a43c45a182e28bd71cc49e485ea8daf015c11346d5939e1bda253c615094d1b461f488f68d9f0e6474f44418e6a50d21b9c441197627820bbc177120905be396893b03c6054432c86d10d9e20cc43d84cf0daa26140198971025a05bc1b9876f0c421f143cb95ff2c6d1b5696c80328d9f1cb40f186ce8da325dc39681e30d9e20cc42b46cf8ff225c2364c67312051b167d885e31f65041601c81048d5b0004154469186a61b8c1bf41419c8e14b455f81410a351a3622c952089a314cc2dc84d10a350e6e0088f92828316341bf4115822a050215fc0010f8d059eaa89277057d00fe1cd88a91742001c4c88a2902ce01a401f8bbb0d122a6425d8bb68d1301a40ef8833106a1dcc93593c68ad306cc1a4401f803e0412278c0012129059e5dc8a29000e26440348167175a1cb42a1839b8002) (ReplayFast.packedGroup 6 0x2db415d82ab040e0c7c1a086e1282d0aee2b8834d006613545b684cf2c320a3c8ae830717ca0aea18fcb6713c60c7c9f9918306f22d622b8cb250a464da2270cc01163e24444d243d5aa160f52258c4b109c113be55d869c892f197c01f429f8956125a0afc15f0e0e0a7a141c2830aad0cae7978f6b089e3d6a159d13b05663f92167c2df004a048c16781292ada25ac16f802528ee4e7c33e929b1736050c37f93591aaa088461b868b0bf621041ec93b707d209cc47b42cfaada0b7c0128b9b044230dc167412989de04a46a142cf896625ac16f802528ee0004151939f0cfa2e6c1ec86d1080e274c2fd8515128e221a094c03302520b3c19593348ac30fa41ec455b84a616c2294c55b0a521854694455b8c2a35f2294d50b0a510aa615482a48a5300e430a81630c02509c1e2948d0775148e18e831b0065148632186f88a0b101c9f2857089cf0aacb0c802509a30b5c014428585ae0a12226c28f08990f9618983e482070a3c08144cd8c86225222fc46d1705045622f8114851f081c14744c9800202740ec9366898f14ac2bd436d9a02364a047c00106d9022e045808e858b17041624435840e10d2260c52128d21b0224cc09d2869125e3319092892749ec0e5448d81b60f1c9ad43fb880e0e521ddcb4711f50bce2bc83ba831700040c5413b82765862139c2a71a6600041398284854f00046b84273800205bc13e9683140d00a60008028840346640e641359bca4cac093c57304e50306060840680330064008882d00da574c1fd40e9891a20840938001050241ec872853726fe03a41e190d919e20bcc87581350cfe1fa40fb931125020054249886b178a279c4eb82010efa0a9c15284c71335124e37582e5076a16e478490dd195e4382179c5370b6615dc378886b097903a609380010bf2439c17980e9140a011448f42f3824e16fc98881270bea0a0429b937f091a00041e18135084a0ce48d182f305c912361e3812689130d8c09e447d804a317a23bc163299a2dca230c689299d0b1eb4982c688930cac01942ab840e000409d82dd05ae00a614284570e5615ac000816f055600043e5865914161124a6d8b3b025a00a222bc9831672286c02f884a850b2dcc23e8b248277115c103813b0ac2113416d828502a20004230943316a51186103813b0ac2113416d828502a23b2a22bc207146600044bb8457063a00ca22bc207000225dc8ae844c8277081c00083a9146600cc226812d1796536c41d89770fca0c7409d428580020a144b9444d800256d450c4449a9621134419862b10de3c3458b43f38bc639f2103c03914d6084c01c8a6b042e0fcc01c8a6b0412081c3dc85ad297223d221ed693085f190c275841087f30cec191916687e700e410a8a6a87531cbc3958b52850b2cb41428b3686eb566428c402583d60d6c10f85192b3203ec201853b03ee009400892db285e0ea416e87b90442058c06a855b0c6e4c7427586c7065e1b9c1ba85150e962be4614833318f200cc46f81970a4e36521f2c17b28dd0eb641c80328757371ca6343a980760b740b1857726190e966158033073700041ca41bf80ae06fa060ca95018104f6013851f02790e5610790de85c723ec10f90de8463153c63d420f8f72087c11088fa839f14c42a78230837b1214a28404d93c6599c6884043808601341e186f10b8232441ad81b9037624d401c8b21037a056425988ba808701341da8d6f0de21bbcb0c845d008618ec31f86112646556c17140438b8216e46ba851b0086083c3488ddb05be266a026c6e30b8216e4a4f839b2c32073c28d8ce908c201320e7d49f073658640e786f10dde18ec31f9323072a2dbc171c4b505c624c487843958c7658641ca439b8de20d6c0dd83fd07f200e4590839587720d4c469438b926a0ff21b5c6e303990da6295823086c3374c0e543458286374c00d4165823e0adc1a283c704460d8437781f509d60f340a184af090a57cc247816486c31ba4250811e868b1bbc8cc869885935a4c0a1801a857f0c8c4d74233896a047a0c3c1551531047e08f8ed10e721daa08fc86719e2465c08f91a91efa0f1c8d283610065047e7be80610b5e1ee48bc811f234e438c01382c9232e0e5484e9185030e0f741f482bf231d061e8718039230a153c39c82310466448c0c342c9804e047c8d395230ea249fc10b87a320bd047e8cb83452352147c87180010732047c8bc918f078a0b247be4345a32e167c1a292d086c3065cab6801a823f0e6408f4345878646a219ec33d14ce09ec529433d800e252218fc345080d0c66288850b046106a6b378143039506360f1872d09fa20cc40e8aa50ee6195c9fd839707e503860d481af036201a4070818d02d90aae06a80011a662c94504880d1c5a2c5a11fc319113e08fc1558bd307c90c664d08bef17a62df2181cb0312e22f4c59242f1943224ec5e98a0685530bc42f8424d8b6611cc2684245929a25da118c6150af908be27384a083075a4c0e541038002224a00dc1831fee006c1e08ff08037060c00d9001078e3fda00dc1831fee006c1e48f308037167c7fb801b020616ac00dc615044639b4017836f03063fdc1ca8ff31ff6153c1d985b51fea006c69d87e90fe64a043ac955107ba093406a8fd5000255620c1cfd504623cc47fe8ff70002060c117900107623fd403d85830606))) (q (ReplayFast.packedGroup 6 0xa430a87b9003e0cec19190ef06460cec0b18001052600cc4748b410baa072c096832d03a1007e01487b90c2a0b7400f8680805300a402180890276083a014c2dd05ae010c04480290729010e10f82210112101c02183c3078e013416e81ad05ba0b5c01484b509661f341678480809b022409d81c50112101c02183dd076a0f0c1e583c7009a3aa472a82470fd24a0448c8b871d1901361e183cb081e09449408089038a279c20383dd076a0f0c1e3826f11ee21b41358399223601ec48c83a30742421c2bf84b9009a123c894426f811207144f3840707ba0ed41e183c721fa441403d891907460e8447b886d20fe15fc25c804d091e4402128c089038a101c02183c307960f1c3f4825104de0cec19190ec84df0e6489d867f226909467b383991eb50716044840700860ed41e18299038a35bc1e842479d6e3ac433f8ea4838b02242dc840700860a642e083c307960f1c1f783f1038a09bcb5286092ada138c40d80330d96103c248824711f107161098089080e4f9422e40438112010c0e240898a32087c18a83cb038a16e404485b3048614cc20183c3004a084c0fb85a30022094428a94fb1e010c561ba9402858f0c1c12686fa858b0e4c8874299853217042df82dd004a06b41ad84e7096612d40dd83fb09d626b473a8387126a176214cc5c10b7e1ee401282d705ba1bd419781ad09a212cc25a83fb058a35d4210848128d2187a148c0570ca1093607f86b9064504a635a86b3179e2e42082c49d1b9d013e0a189d90035005e00b82dd035a16fc00b8025020a17d401083c7078616f430a82910002013c16b812902460a62082c1ad020a447a0d6c7b9002e009426881ad078e447a0d6c017004a134488f8017004a0c5426883fb035a010e02183ef049906b600b8025062a13441fd85c117920c7c71a8e7506b626b44a881b90376144c0d682c70872278c0a1803f171a138218fc02509a213d41484315802e1ee418a821f05ae00a443642fd8f7221b2168c001210a3d9412390f2858f35d449a8bb4802f4c443dc8016809f0eac1634017a5ea06ec62f8537002e013c18f858b0b6e128c49a96a50b35005e97a81bb18be14dc16885110a2e162c2db831909460d4c00b8935044e01741c7849b11090b4697a81b918be0d6429b9197076a0e2427a85c3080e089c37582e503ee0bf428d8011276e438c10880390cd20b421c4c6150802223c06e43538a22163c2c58319250a187218fd2f5037614dc02785110b1e162c25192850cc60e24352404f89de090c02743158c2a43042f9858d07c20c62121c52d0c2a0c54156868304850c5630a822506a50ba696e888b13262bca16cc3fd076e0ffa161c1510ec90aee31786a9062a5002124c72301b61b1204fc09f04910aae2e387311011027e04f8c40853f262c5cc827913850a4e4e4821f1c250a4610f886c83d7088c0f5827724ae054c89941eb843e088c13b81eb050f000406b85e3236906fe03881bf080d07ae10f8215044600dc13b905903de2fc40f58071256e1c64a4683fb095a4cb40238f6b07ba4f94360802d050a063c0198395032e44dc1d98455223a44ac08480fc850b42bc12e81be84ef087c8db41af8ed2016c2a941a385b612ca0c6c16314b22b740968bee82ef153c1b441538bc604e6000805e81cf38d40b28dbe81c312cc08f405f81c2286402f818d16cd038602f8b671432054c5b980e7006604e45ba80e1168a0cbc0bb84cf09d613a45b08b6d02fa102c9af8833105e2074411815e82ef1ae40198a1900be2d9c37d92df0c762d8462c8143216a10c46e48b6c81c32c9401980e702ee1dcc070417796e600cc18981770e02039c3e983e505d20a4459b41778066039c50c8b2501c21dcc419949c81c32864096805f16ce078c0a980e102d905760f184f925fe157209ccb2508922862073cb530e6a017c5b38a1902a600cc2a08b2481c301a45b994cd1301017e50c805f16ea1124592405f80be2c9206cc1b3274d017e01980d916c21e345a982c905ba0364164803316c21e345a9812d03ae2dcc02f862d050e0b5c59b40d981b211f406c803301ae2604073830706262d1435c8e4301c1039e4c0812d01ce2db403f805f0956198c16e94dc81cf035c14f80e180be118206ccb530a46457206bc03301ae260406c82ab004a2d4a06cc0d71302317c2b840d7943215c406b84d516da137c5ba86b7057600e406c82dd040210ba06cc0d709aa2db426f8b750072254415d86b7278205dc5b38153164a04b407084cf03ba2dcc02f953101b218843cb8b4481c3035c26a8b6d09be2dd435b84cf05760c1c15592df16a60a141ac40d781ae0c1c1558b5301c20c7c1ac40e181ae0aac5a980d503ba2dcc02f8d411066038416b8b250ff22cda070c30706b1035e06a82bb0072035c0a5815102a62cdc5b380e1063e2e54478815d0956586416c835904ee04e2070c0d7035e03545b98d4110624bf4a408b2481af035406b8b731a8220cc3b9822d1649035e0ee8039063e01a427b8833106220d441d877325fa49ac070816d0346035ca68829306862cdc0738b1085772d8416182bb0ce60c7c2b8835908ee0c1c4c08a1926e200ca2bbce7b01b63cf22b8c2ab16a50c7e16e857116a50aee5b082c316e6017c164857116a60b5c5928a1911122cda155c34d0ae20b0c5b0803309aa) (q (ReplayFast.packedGroup 6 0x132037c7b900dd02862a6854b09c6279a045c079289a38ba004c28900121eba037c06f0116481c002917481270a64519406f842e01ba046c4d31a6901be037808b240e00144cd406f872a000430a8221044614c404693ff00de3e6442792070b8605940199203032e55b480d408d9de214c48368395007242dc136825b26360e540008f990d461592045c59f072a4814300815280df45d41ca859f00021a8411089eb00bd01b6227826880cb0abc050405b85ba0b5c6a14035816e09f43334007940a146407780f7006a001a012c16300020a3c224818a800f01940128a05000e0f0c1e084110762016a003c025140a088c34f80a30956019407780071722533407b806d0a7e1a6407381af066101b650282230d3e12aca66800700da01bc07780f7011a045c329805b01160b2c1d9848106760ba202dc0f701de533450282231722023408b800701e6016c049861703821792051c025140a088c256869e811b281419d84b080cb0094a668065011a0a6419880ff21ad02360778007140a088c5c880f70ed20c1444d850d0ed5019650282230a7e00960b180250002035c103840308fa01cca56806480e70004439406582c60094103847d0002035c398828f03c613f441987f700c20e741b7891506ee20bc402821f000e03cc11180d51f360de42cf806516264f141878f812142113c0e94065800209eca1e8b55169e0e7c3b083d91dc62cb202dc00701e603bc07b876900b6024a012c47d02c6088c0798007043e03a423f90e680470c2c0d040078f72001c011821f21b1008e0038223001a058c00080d71996058c00080d7000e088c07b80ef00de2814201800d00c20094011843b096a12bcaaa808d299a12a4147814b0e622574091888302a6111a011c023040e058c25a94cd0ce1008e11180f701de03cc037806d055a0ecc003800d02c6330c272827f22fa054c8bf4007859e088c07b80ef00de01b4502800d1b7a035401780070002081c032811906e21fcc3ac80a300e6008c11b8475022e1da41808557208a12bc25994cd06d9046607b80ef00de100c032802502c6001c00080d7044628140068061087612d42579555011a5334254828f02961cc44ae8123089e220c0a9827680cb058c00382cf044603dc077806f00da28140068dbd00ca10ec0a1825115b501961038001005e058c06a83710fe61d640518073004617b423e8670800f088c003912f000e100c1c99111259e1daa003ca05044603dc077806f080600940038c84804b2c2c26b4007844603dc07780f300de01b450282ad000e115423582cf005e00346de811906e21fbc42a802510fa549c0d18673299a0194302863506da331a032c2c52251009611180f701de03cc037806d140a0ab4003845508d60034167802f1b7a04641b887e9101e009433984b3090a146487087fb0035009611180f701de03cc037806d140a0ab4003845508d600341d98cc3059e00bc6de811906e21fbc42a8065050600941ab80670c463272141c2df057d019600694cd09560194011811717a206941b68a70800f0b3c0178a05001a088c6de811906e21fbc42a87f30eb203dc07780f300de01b415684cf0806058c06a8007005212d42579555011a09642e48673299a135c2ac952700e6028c3588c850aaa18c430186050c0e226c8684119940a10ec17c808d028622ba046c0ef01ee0464141808d0ca50be621d8a0502862422167c40300de03cc07780f704460b3c2158b0b09ae3d8a167c22301e600340b1821f01ee03bc0378403040e3e040a995d909ae3ee2156c403001a0f64156809107be130c11e42ad88060f6404883df004604644b0429f853e2e5c4df829f18690a660b182071bd909be2df84a684a3054c616424785ba13420e4c05f054e1b2413e8a0714222c120b7c22106b1052662f85f718650406347861502920724080816f054d040617c868d0c2a1a3c2a88149020214b4963831908be090c00f8271080e070c40f83d3075e30e4156416f8d1e12cc396855f0d1e052430a85bb096a0724000882b02de017c1788bd3253e2c120e4c1c9012a0bec12186150292040422f83db0d1e0be425a84710aa20c6428283468393091c34686150b761a3c0a481010a5a4b1c18c845f04860f4c20383ff0392370425942478c2a16ec22f8395076e3d6c7ae82230e8905260a4816314410526121824704461a3c296846908da1164acc81f722aa03ec1ec801302920c6420183ae848f058c34782ac848b04b400d420f8aea0dfa0e2cb210e09013e02780290286083c01980010389083e014834d14a609141a6820f14a509163988b1f00021262107c12d03a30b7400d404f85ba013a0e2c34d14a606b63988460811307d434d8de504024d62021c17d016e4432014c043189a2bac01489db00be0274000844114cd010e04482dd0085022663a805f15d6300419393fd1802299c0a180871f16022400d40d9a9421f8c41b94ce81130b5c611404d83ce527406c895c8087050c043801a805300a40128c5f0053313402f8aeb0642001c12c8671113d008638087090bdd007e10493e4800b00a42df801f00860f0c01485f505ba0084109956d05ba00a42fa8615078e005c25a84b3000a349c2404043843e007c1e1802906460cec30a956d0d9600a40b1832306760f2c30a8001006629b42468244803f) (ReplayFast.packedGroup 6 0xecc8e8807b086601cc3ac814e800745ac002814d0f7202548eb84cf0006086400683d88007419c3dc91c5029a02a48f7867f0fda21343f987590e9e1fa43c580f522d600148f6802f1b96087c87a8ee900021ab406d80490e7a01dc03a800300d6140c0c982c3040502a607a81cb22d61ee4054821f0d5503d68b5800523da05343dc91c5089634ec3f98759043e03d4774414d829a3e4207ac0f521e901ce293880310a601ca0a6d1d70f7205348e241578d62227c2f58adc829f1ab487a414d879647b4293800721ea56648f7814f258605320a7c00107920edc1e591e923a255048f6414da562124a098c0ab026104d60008404826313ac1f14121824214a405581630c2a51d495b8037042a067c03882630bf61ee402988bb096657e44c783d92c0e221a090c0ab0c2a2814847406180c20e52089d3e507f5040e30a938e81f702ac30040f3815604c2073c6b1114502ae98880ab000a185407383c30b5903ae15c83991b1d039e0558615090d031e3718412815b185411340ab8c2a11940028af51335028e4d5848b00bd01fe1528c1f0f810186103847d000e01fc07d81030002058c02f8061053210d4b2b40998f720a4a03fc07f013208842ed8217013301fc01c80070132028c57a80c7250a0efc03f80070002058c02f95df0426028e1ba8226813301fc003848680ff11f4111800102c6017c0038299015603ac21a9311206500ee01d8ac480e7001c638403b8c2236ca012cb7d2b862892006ca4515a9002e6448dd2800f01cc454807308fa1ee400381630016283c51b8a590e62100c52885c70132003452986b113f2374c463832709ba3efc2af807e801b11f40b1800b14b2100c52885c700e60094006803a813311f40b1800b14b2100c52885c700e60094006814300771ac4462800f14b5002e039847d02c6078c0058bef16361cc4555803b17d6050c6e9949d10624bf426e816308fa2fbc39887b9000e100c5f485c7136e143c2af936f00ff30a40d8968c8077058c23e800b17de078c0398025001a100c5f485c7118a019c007c36d1b4d002e0078025001a11f400584cf169600ec33286430286374c04c87050b8a01fc0f180730f72001c463855f05e9026637e824d0395002e03f800f0076002c0f18073004a1b1c23e800d261e20cc41788172606201404c8307049a0c4419386f90a4213cc56c8621164202b46e9845315ae039c54b8c65077a50ea04cc00f004a11f40068099099a050c6e984e90146410204cc1e300fe00ec007866500e6009423e809901464e7c07981130a5e17142d488c68227009423e800d0396369c6e940f38c8606441b040a3804a11f400687b9000e2d2c32181012536374c8249021073239e204cc02500e611f489680990c8606440a18360813319942f48cdc80ff078c23e816300fe315c6968add1c1a135497e883109ed01fe0b1800d001e00942668029026600ec35b84f308fa1ee40038d2d15ba050c0d484dd0662062420184e9187222842a28c1c801f00ec005847d0f72001c0b180a31252249c62d872d296220cc418877325fa01fc62b8d2d15ba0634452822d02e21e9c9008029029a053c013809918a6003c20f881508060d0420684170662088451f407f814611f40b18c5b0e5a11f40b18d2d15ba063403f40a38146078cb1188330ee601cc23e830b02e22b7a051c4030076078cb11882f100a1cc4039802508fa001c1858c490b8e231c2af839707ce26540d98ba9274637d4102843f211206aa01dc1e300e611f43dc800702c600ec16f80a3080603cc2e3891f118d028eaf88c5a807701cc012847d000e028c01d86430d26050c64340a3814611f41a240a3804a190c23e800d09d62d2a005c47d02c6017c398800b075a2cb2005c16300be078c039802508fa028c332800b16121724463855f05b61a6407bc6430689002e05180071bea002cb5340a382c6017c0f1807308fa1c0a039c00102c6035c23e82070e62048422681e30532527441d87e500e60c741a740738002058c06b847d040e1cc4226949d105e201409082991072100c039843503c61ee40038b09165a209c2e58377169e4bc4a9380a304420a8c61440a3a56a55dc00d402588fa028c14c82070049028e00380a308fa1ee40898135067603da09ac47d034903de11086ca8147044c1ba811301ee028c23e87b9000e088408cc40f04a60cec365411388fa0afa07bc40308fa07a40b188a902d62fba051c47d02ad00360b1800502320034a6684f516fd003608c824301ee1ee40b1800d014318a409a400d8232542c3588163000a14ac0058113048603dc006859f0f720594593866b0ae6028414080a2826b0f1c5934119800a1ee4003822708062bd42d6411790da2e8c47b40f781ee058c08b955502322884251800b0a56001462f87b9000e058c86084db02ca138c2a782c71951046608b9555000a03dc62f800d000e058c09a83cb1af20ed41e391551722132c19d811902860c8c0c14135800a1ee400381630d3218ec29986e306d614742fe844482330e441684117800a03dc08b81350402317c1fc4117800a002c61840f7800a08ca051c16300be028c011844d293a03dc57f8b1281ef172413d962116a903ce0b18c4706163122077c58317ce5562073ccf70a1e2e7a06ad1ad21ca178c8d740a38e660ea45aa404d80d2)))) (q (q (ReplayFast.packedGroup 6 0x11c01c8055011e015c02e8088811f02ac0038af5090d01560558047000a09742dc85c100aa015c003809880ab015401c80899b6e141a02bc0390156001403982331e2a0682023c009008e1ee447b4047815608b4002825d02ca16e42e094511b6e24140e683ef07ea1ee41ea4043800a010c12e85c10b7203e40638c688087001405582250252157c2cf82010b8a023c02181e32a3a017a021c08f000a02ac1128129040200e42e2859f01ce023c00280ab044a04a41008039045a17740b28089098e0c1c2dc8bcf0abe02ac116859f008e4fc40ab889f174e315c06a84d50085011e055823900ae053c02383a7047600a426e937d049e42120a7cba717320d44028405795ba015c1a88ad0811f001405582250252080401c822d0bba059404484c7060e171429594cb0f2e35240ea81b7043609b402f808f15ee2a8402b8a0115a202dca4d94af0691023e0558047170a28bc5e08051025a01a40be808e808f02ac139814f008e08ac26a908484e702ac04e839507962d8c7b284d5187d09b62af859f2a390836002825d041a5452134c7b905c5098e00488f6849b02ac039824c841b001412e820d28a1097e003806f06de1a9212ec009044d01ce2ee80d100e5096e55a846684b3068c6e9849704f222a2128c0ab0db509360038292848f0d0c05b87848487251414e40af9ba6288c0e5400d9bda003405740a9801a02a2039c00d00e5028e00680a2822700340894181801a06020e4c00d039108fe0068246846f00342734233801a0e2a09dc00d0275013e006804e845b00341fd4219801a0a9a10ac00d04e508460068456840f00341784203801a08fa0f6c00d060507ae0068bdc81e3003407841e9801a24d20f1c00d04bd06d600681b483c3003431c41d3801a49ea0e0c00d12fd06fe0068d688367003469941b1801a34d20d7c00d0f0506ae00687a8817b003405e41a9801a2d6a0d2c00d24bd068e00689d883430034b0c419f801a07820c9c00d03d90646006894e831b00344d2418b801a267a0c4c00d1341060e00689a682e7003449f416b801a26120b1c00d12e10566006893a82a700344c1414f801a270a0a6c00d12e905260068956827f00344b74131801a261a070c00d12c5037600689ca81ab00344e840c5801a268a060c00d1355027e006895880e300344af4057801a25a2029c00d127101460068996808f00344f24037801a26a2004ca0500a200dc006807100ae002411180c5222a085482b85492276035410f8121008e0fec25984b507ba12141c287f50fd2014c88392b101ba3f94235913480a7014406a809f001a087c090803700e2015c38c853d00a6030206ed2b10cfe3f9493d8f6680a300dc006807100ae002411180c52276027c10f812100a21c6495b8c8102621d0406e8999220e0fec16c8935085644e42318285210d031601b800d00e2015c10f8009018a436a029c009001a087c090803700e2015c02983fb02b212ca062c09f0012003410f8121006e01c402b82230e320314070813199020302070c39321b1037604f800d043e048401b807100a2015c14b8406818b0e4c004821f018a436206ac009001a087c01b807100ae088c45d869f018b027c006821f0a7a0024090803700e2015c029871907f603040ac80e0813f003401b807100ae088c04c4009806e0034038805704460264006821f0242085419a8215006e00340388719043e088c090809f0012000402f80391a6a00cc89081bf09be0ecc06a4009869a00dc0068359065e28148908d33192e04fc01c849f001207aa04fc00d043e048438c87950f6604fc122809e815f027c434829f026e0d2a054c2a70c5634d2004c01b055e45048a1908d20b6178c004408381565392003c007080d020629c846d0c9d00ee040803b06b2007497a81b9015618543dc8a050db63e4c9c7947501ba00440b94081810602ac01d8221271e02042fd821f0f7214ec0fb801304ba0236470820b073204d2042c21f0f7214ecb5283ba810702ac01d822114be020c2fd85cf0b9a320c0a196930bad020e01d822101561a4c53a403b815618544e985fb28ea173c01d8131028500ee055861513a61bdc07d83c1015618546a6938f0bf60df44e986f714be03ec04086c7174a0ecc01d89090156178488191312232420c2c48366807713ac01d84b4810302041e480f2810302acacc86d480ef13ac04240758156297a01dc615015612eca6582dd037203eca3a85fb0ade0484640869d0802173431e822715ea00ea039c0ab071500c6006803d0f724c6c28680190062087c28493ff2ba602bc2fb88eb010201cc49581ed055101ce1aa88f710da31ec04180ae806300641098529001a03d41238bdc80334c6c28685090f724ffca85800d24f614a4acc801b0032000406b95df07920edc06a808d00ee02a48bf9193006203143f4927f250203d485187b700ea096412d935913724184a138073042103d600688ea815300040a9917d07d64642046c287236d01de363800d27fe542c00c85290002035caef83c90f7200f41db80d524f6006c369917f232600c406287e924fe4a0403a928f214501d600087b72a0e096404640198f724ffc49280191a420e52039c1490acd01ae0f7848880c31a7c20884eb19b500360038060800745ac10f916b000647a400291ed029a1ee48e291d71dd2) (q (ReplayFast.packedGroup 6 0xc1c67c807109ee20cc41a877324d6003c00a89f900d215a40b6404180220c1c0208001008a015c44f8aaa80af005c0068b4b099e1ac40088307000213dc2788835031249ac04e92f311f901160208001002e0044006803b065e0b7420884cf003e0044183800d00ae077402284f7031604c4417822b0f9e05fc89e803680af027c55989111521007e16e8011065e00ec00b800d045a016400f80610bba198c1794045813a4f5c3bb8be28083005c008830700822c6c44f80930072020a020c03300220c1c006803b065e0b7402f8b1908221cc40bd84cf087a3efa01ec13502c2113c0c74015913e374a008c00d04de004400680050dfe36fc24e8697038e003400880050df21ae416e849d043e03fc09d86ca8023003400b8104801b190c02b800d002e00444a28126802300343418705038a034401c822c801b19040fb80090022011400686610cc61a141c78f00801b00340e286f1007a01140688057000e0f6a006c01700ae011402080af002a190c31d86fd0d6e10dc009803d01121a4c35c86410d0a0bfc06883db07b2095c1f4824306b20dcc104800c8113002402b80170dfa0f6c1ec8ced04ad015e31d8641019202fc04486e50de60f040038b21039a12f41bf866300ad02fe04486e50de602fc25e91d2817f022437980af0c761904321851d0286072c57d80af0cbe190c0d189112d25022605f80af011204cc3218143019600e400d86931fc1022605f808900a60c9c0ac40898c76190406582ed0a3a35d42e284cf011228044f989fb03ce1cc401a8bd3016e0312044c0bf0c76190406582ed0a3a35d43798313019e22d445b8a271496022453040cf817e0c9c31d864101960bb402f80bf064e18ec32080cb0a3a281c26780cb0b8a09f406740bf8c76190406582ed0a3a35d42e284cf017e27d40b981af147a287c51c80cf83b202dc398957f006a03161cb919e817f18ec32080cb05da147405f8ab31522027c4888032817f18ec32080cb05da14746ba85c50e2e133c0578621025e075c06780c1018a04c41a180bf09ee1cc4419882f233e207440b882306ee114420484e9006e05e40af814b0952060a067c1d7015e04bc31d864101960bb426780cf09ee20c441a92fd24d6132402f40cf8c8218ec06582ed015e04bc32181430a3a07440978ded0e620132065c6f30dca13fc1ac86e5039a1bcc07f8641157613cc31d811b046a033c06586e5097a190c0df82591fc1033e32181428197148c37284ff01ed02be05780cb09fe12f408f40cb8c8218ec00b80af0196133c37e8643019e1474176867101a60c1c44f40d38c8618ec32082ed00521cc4067851d0ce203746e9804d14a5032e32180cf0c76190428e82ed0ce200a401f8d750b8a032c9b681e114d200d4abf84831889032e321863b0c820bb4014851d007e034c067830701aa038446688cf15b2079406587330636055427d40d5860e190c067863b0c8214741768029007e034c18e83271242288c49180d501b9034e32180cf155e2fac0698321163d03560aa90ba81a7190c0678beb155e076c0c680af0c761904363801701a200a40d5930727d2133c26a87e30fba1f8437e8bff0fb64c0c42d80d3039a07142e2851d17ea06d443090ff007e4f4c04e851f21ee4c52069c66305ce2aea068c63b0c820326176820f019102be32180cf015e2fac55786b917c20c3435b8bff031a135498380c7005102be32180af019f00ec02740af8c861ae437380cf028602ba067c6430d72505c065c309063a2b3a039c70500e5032605589b2818f02ac22140a98156040a050c0ab13a50266055856e811f07bc09e40899222061a032c52500c901ce271826680df133c132406d8332032202ec25300d901664f18c5c80af328c14886aa80ab1c3407240479cd6034c7ec40439bf62a6200bc0430156011c860859100aa08b49db87b90c52005c5e289e702820e541e38bc900ae1ac4055859f005233dc01f405780aa0e5402187b901562f144f380470282028202ac0430156011c86085910c52005c0d081eb276e056c10e825e808f010c002804700aa015c12e945115fa2bd40558533092a33d400b93b70341015e004804300aa02ac02b853310d616cc25e82fc80af55b40048043072a0ed405583c7008e001402a869f17221ee402b8eff04b9015e4a08481098a013c192889f18963144269826a80ab011c02b80ab0086279c02c83f101a2015413480ab0002035c10c856b249602a40d94057808e010c002825d15ea015c002825d01562d7429b8acb0419015e29b80ab0b8621ac0d34055815609d2023c04700020152023c04707960f3c1494047806602ac02e804700ae01cc126800706de01ba02ec395078e0f0c4cc88f70856065c0d2819c80af02ac01c81a1299606ec0f48098808f02ac0198043000a167c023805504ba081410c81b1297a06ca02ac3950786098a023c0ab000a0154116825d008602ac4f380470a6e21aa02ac0ab0086279c002803904ba011c0038293077214d41e680551596070c3fe94b500122d7a02ac0ab000a0722023c0ab00e6033c1194043815601541168043008e10a40bb8233019606a41b48551000a044c2dc966709ea059414081a900661e2440d4055808e010c1b48551000a02ac27a835902ee0594ab6805703d6001c07a83a4808f00142dc85c104ba) (ReplayFast.packedGroup 6 0xc1c0409f800606ca049c0030125026e0018a408133000c0c84091800628ba047c0030181022e0018a3c8107000c50040518006014203cc003154101de0018bc680e71ee4593405980060162003c7b909d6005c9ac8083000e34dc23d81d301da01cc03b836d05be084c087407780062e6c00b83db0442069411f86d10fbd01ce00b84eb000e11ec69b81d301da4d646aa808300f201dc97a856d173606e49c184a900e612ca03bc0071a6e13ac23d801703a60f6c076807926fe142c5cd932d03260ebc1f68110800f022c04180770062001a03bc003000a016611f813a800f000c0458c2109d6005c1ed8083011e108c210848f0956001c0028003002e01dc6a68c3300b2317410a408f8116308400b842f0965022e275845b164d020e00b89cc80ff000c11b4079802e225203bc003000211340198b0f048901d63dc800480930e9c01d4005800a01241108c9c809300141118221198e012446a800300c2006410b8531039e056c1188953030a1284160805d002e0f5a02ec00307de001a024c005044608846638061002e447c48081cf1bca07d42128bcf00fe16741f482d2800b000c02e800905ea23ec15889250d9600140138dbd00622e94207807500c2084c03b8ea520fe441c82a8135009207c403c8751109228ac135822d07ba0ecc01380a7001604ac07e40798a8e1e2c17595490516440203bc40f124a00141af92b10fd21fcc3ac80771d66238482b9087009253f40958b9280ef4ac43f4835f004e0e6447c8e81041607c46f185850a8e342203ac05d05ea0abc65c86cf0c8901763dc805d00e300245ef405d844243aa026d3b70075011600180068077000c116402f8412146a013d0e9004e088489c40278f72002416a40038a5202a4001400ba1fa0e6475440038f72013402280090c2a0284079800301561784120800b073e00ec1d9826b081e23dc43682d5148a017403880990b2e1a4c0cd802f17be105401f86d3004e27146314071896a12cc21d802718aa23e2013c24b00f216149668d1d10922144752910120aa49fc3c58757004e0124aa482cd0a8e4cdc03882bd219e0bac1709509098101762a2848f010612ca01dc0f30c2a1b42005c0450012185443680ab07b200ec02280ab0006002416a8615081e090402685e10f4a2f7c005843b08aa11ac17a8ba500ba1b2c03a835f073234ec75487e9042601ec2c195631d0207f41058e9f05de042a03acea5220243f41b286050212023c109905480bb0a5402e90fc801701d402280090c2a013401d87a5099e028433d84b5085a0264b26838d028e002a01dc0450156002403a86150076094403b85d11c7e0f640a384cf0017002c17a4075808a002430a88f6809b002405680f31a7a002402286151d4d00be30a80a104b5000e30a80bb005e000c30a808b015a2bd43dc8529066500be001861504ba000c57a81210c2a03ec30a8a4f005e0f0400186150b5900be03a85e10c2a00bc79180eb1192009c06d83b10f7e000491e832924b500be001809500ea178430a90e71daa16b400083b1083619f43df9191009a00ba045c12100071ee4001404d804e14940b4925301b603ba017c02707ee2a8c06d8988800714a430a8003008a441a001c0ab0122000c022809b005e17841ec86152272446c02695628007022c04d802f04521784055809107ae10041ec8615000244e46c0911b084e160c004800310da23dc9cf93171fca44ec159806506ce43543638cd705ae361204dc615008a3d9a045c615008a3d9c0558091011601142f083d90c2a00bc89c90871a2e0136004843b10da01349cf82b28123185405d861501f60ecc04d800101160f7c04890af0012084c11e929310da23dc0668c6c8137087c30a80fb0766011489a910700ea178443688f70136421c1ef8091215e07ec11e409b9ece00bc1bd8d172a76262203ac615015601d489c408b8c2a02ac470408983e6182c3c34071832e00b4405406185de0a84085880d0661016695a835d0965015e51b818900d2062451b805700b22fcca58800f00cd01665eb818880af015c0c48aab106a49ac06f8b1a80af015c0c480b908ca2fa202bcaab146e2fbc02b80170e6252c496c881100ce2fcc00a8bec80af20d493580930312038c04e8b1a8053137c9ce883110ca4bf441787cf10761c9c19f86df269205ec45686a9111a025c36e86070f76091c0148748809b185402b864d009a020a02bc6150eda013604280458c2a01d2014c0b50115003e00780292b920042007c011060e505c007804100220c1c00b8069033e0034096817129b61dc43b9873125fa20cc70684f7099e1bdc00a80c718ad00a60148001141d00a600786b10082005c0088307008a013402b802914b205ec54c8731008620bc41888350a8602d405987cf25fa49ac00a80e314ae026c26a86af04aa05fca0f8363123207c4607404d80ee294a022c00f0d62010400b8011060e003426e813709ee20c441a92fd24d622f426480448053003c020801700220c1c006805926e204b40268731186a3634014405980ae003c52c8a99106a49ac071809d141d015e0348a590082005c0088307001a2a6441787cf00ae1bdc20886b90d6e0b6c52b8a4328e2292202bc00f00220c1c26793d7141d011689e8b50802b003489e400f8066005c00680411696133c00086b10022))) (q (ReplayFast.packedGroup 6 0x23dc01d804307ba0ecc0e9840f028a005c01380030482002c00f83630b0655440b383990e8e158c75680891d3d010e2359270803f00ec1ee8017048211ac0a281d30012009c00190fd1eb6433c35d955124f21ffc363881309da12dc00f81152201007e004860b021a007c0de841c806f005c01b83da808302dc021403d865e004201bc561008900d60ff801c8063587400e402d80060562014c0290c5a014c0418a99106621bc0ca89f7005a12fc4fc402d8106014c0198911101a27ca014c673005210ec09b8143096a40ba014c045026e1374366883125fa20d493580290ad60264264805e805318b409b84dd087619cc0a186c10c9a07749b18655005212d482040298de60a6c0e585dd064e02ba010c27d0b921eac42f8261014617ba00ec00302c6282403480030026058c00e80210062015c01a8cd5101a2c0a00ec03100ae00741838f18803b01040018b29006e00cc3398a0902c6004c010939d10624bf441787cf03ce236446d801d007a2c8c0238b19269237ac08388ad005a00a2023c01d00062c7c272816300264fc49f78b1d073e0aaa01ec5a10b4a4e74418886525fa20bc4118805117a354c35384d927ee00b409280972652189430288632502203c41e87372a9e10641c18d58806f000c0b1801300424e7441a885b0e6251f458180330062015c504883110ca20cc3e481e7002e1b7c58c8f192996203418381bb004e2c5ca0c803902a22c8c58092e0804300c402b8003002e00cc19684d516460054010807f013e203445840218006005c00a8067003a2c7c44a862102c6004c0108676801b003420840318026000c25f8162803b0074017c003006500760ee801309ba4c3c41d87e5003a015c04992e8803b000c00e806708760b74164401d805e077400984dd261e20ec3f2800302c62c5c4598057101a0072017c1dd00261374987883310de3c34010c56b0025007600980030ad602aa009c05f0007000c00b81d30f7200040138037003a174a001c017001200f4000839500260f140028003044223545ea81cf0ce643648758395004e149c31983710fde0f2442a87bd0a01000e0018001007a00241ca8013078a0bd45ef83c9006209ac03686ca802700040138009007a004c023836f004201242078bdf04a6092c365802f073223e464c806100ca3a7a017c001004e092c6c088e100ca00ba024c001001208840e788d4808f004c0008027008e08843dc90d8808f000c004803d00021ee488380051d4a026c03380690ad6023a01ec017006e04043dc8a050002249429d80032b32004c325860d0c1e00dc0008101010a0732017c06121a9008600082f5039e011a00ec037273e0082009c037003a04043dc8a05011a14ec0808693140a07dc113801311ca12f42398599005e11d200ec0030f72002401b801d00020e5401e822102de0ce4117805d11a900760008027007a0074027811705ba089a01ec0090002009c3dc811900021ee42af82170f12001400080bf015900de01b8221023d00de004800105f900863c480010092167c000937f0012142c47b8b9b27050076a9d801d00020024010844f05e900862cf801d000222bc01e832b04a63024414800912820acc0b48fd91d4a433c0f98607020e00841d9839480430cac5d290fd01920d8c2c1807b009643ea00fcea5072a41541d9806b21f9007600080708007030400e817313ea07640458001002e000c06580552c46244405c882f106a20ec50f8a390f9e216c3f285dd27ca357c0fc8057003e20341468067146a15ac18b8021016100760018001003a050c01b8fe10346021c3989434806f007406080cc803b030401b804100de18fc94d810101021164acc80c10876000c0658001002e009c7b28f2f174a3d9c7ad8f6110ba147c08487e90cda01f44078f59003a3d5426a8e4880df1ee400180cb000201bc00b8b6507b200ec1f480090ee901be0658017018d00de00180cb00023d8cacc80728007032c00b80c100de10ec01b80950c8e000401380030b4e094c878912d003a1ee49bf90d322063f84083819700f902560608037001a019c037863f0002005c013800304a60254065810101020f6444f8057051a4cf42b588e0806f030405e80030002005c01382530496032c9ac8d552c46227c41780570f9e35344a880cf013a00dc0bf818a80df030402080c10196050c25a80011fc244b43dc806f29e1032e27580d107360f2437980ca81a30e6c2678001002e009c06080d101a6094c00184eb0782050c4848aaf27ae0632069c0d107360f240008f6281a3030402082b6819f2ac40bf8aa8819b010425a40cb8002005c0138011096a2ff2063c0310dfd03063dc80c7018200040918004818f003450287b92b3214ec0fb801301961bcc37386f107b20f6c067822101a2033406390ae81a31bc404640cf85ca03a4066d35108e6184411e88868197005c0608a050f725664000802701960884000840f0ab61b2a065d59908f1031e99e86190b0d030606080c70035032619b8908818f00040608221043e1ee417a40c1a85e0302062c11f00364a6c060c0070285028e2af81f904b9000e00180a2817f000c089404f8006013a05dc0030271017e001805e816b000c22640b380060842057c003040d021e0018086815b000c10140ab800607b2054c0030679029e00180f08143) (q (ReplayFast.packedGroup 5 0x5aa002c0130002000c0048005003a002c16b8a9900b620cc437800f143600a45058a13000e0652007c013001601640d640078c42001a005c0130002000c0048005003a1cc454c8011106600943e18a1706b20cbc16480c500660c1c003812d0c42235c15a400980260004001873105ba00cc002801d002e004454c802510624bf40048a1d085e00f4027865b141900260008359060e004c0018731002e20e47068b3b002a2cd2002c00b00b2001400487b9044221b2005c11f000b002c02c8005042600aa002c0010006002c16e80590009002e000801d003e00940f38d7b106621bc00580030062004a005c0010006004c00e800b003e079c6bd883125fa0024363801706b2532c0198339060e00640dd84df001e00e4061822f004600bc12480a924ce2e8c013400f80020d64363833900020d64005803b001e008403082f7097a3272018c11d0165007e00987250021001602f8bd30142077c034805f0b9200144628152800b010402f4001800a016400280b50002006e00e801b006500160188221000a002417e400580061ee400f800b0062007434980048063007401a811f001600c201ac0090f722492018c10100e900be09b84dd02ea15dc06d83f2801f0134007402b817e003a013c0a7001d0096406800e804709c400740218bba003a00fc6b10046017a008ca99106e0082007c00f004e0044015832f008a007c0088307140e27cc04894210059007e012801c8023004400f800f1e32009a012c00308910046007802f17560044012402f9e3200ba007c02500620d34001813f0066003c5978b1480630d34028803100ee003c012403181221ca402880d9003900ae0158013005e0b7400b803500621cc40018045001a00cc267815d003900d60188013006a052400f801d057600fc54c88330ee600dc25584a5153900de00f82dd023d00d601a803180062c1a017c02f006d00960188043006e1cb40178a25004a536a018c031069a0704518873508c2010a018c043008e00c44f940478e6a52c425f883b0fca01e4792801c803704b400d404580062c52017c01d005600bc096801b05ae000cb41401f803e010e001813e803f007c01bc0031625009e0018b08803f007c0f3830b004d00ae0018a06804f0294048401f81762a64419886f0ad6210c00e401b823e006c005d56d028611ac0e9846f07b603b4005801f148a1e2400485ac80170164005401f801248b49bf400b83a6002400587890cfa00dc47b400b872a11ac0a281d30012005c013878900060f0420788f700760ecc1ee804300163acc88390d52252446c01581f3021a2ab403180fc80171e24004846b0782) (ReplayFast.packedGroup 1 0x8003000a00b4003818105ae006a003c00700260004001801d00660b74002802d0e62005c006803d099e05740a6400780060014016801d0892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39623 : (runProg 6 (evenMask 217) (s39623,get4 s39623 0) p39623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h40 h44 h48 h76 h78 h82 h84 h86 h88 h90 h100 h102 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z7116 u28 28),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R Z4918 u76 76) u78 78),(R (R Z7749 u40 40) u44 44),(R Z940 u20 20)⟩,⟨(R u102 Z2059 102),(R Z5569 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6594,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7403 u88 88),(R u65 Z221 65)⟩,⟨Z1197,(R (R Z5077 u78 78) u86 86),Z1197,Z1197⟩,⟨Z2187,Z5867,Z2187,Z2187⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6765 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4372 u90 90),(R Z7525 u88 88),(R Z405 u88 88)⟩,⟨Z1496,(R Z5192 u78 78),Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z6116 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z6851 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4796 u86 86),(R Z7651 u28 28),(R u79 Z656 79)⟩,⟨Z1783,(R Z5424 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2701 49),(R Z6389 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,(R Z6979 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7133,(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4953 u76 76),Z7765,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2112,Z5629,Z2112,Z2112⟩,⟨Z2965,(R Z6642 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z4008,(R Z7431 u28 28),(R Z269 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5099 u78 78),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2236,Z5980,Z2236,Z2236⟩,⟨Z3124,(R (R Z6794 u28 28) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4525,(R (R Z7548 u40 40) u88 88),Z455⟩,⟨Z1514,(R (R Z5334 u86 86) u90 90),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R Z6238 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6877 u44 44),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z694,(R Z4815 u90 90),(R Z7676 u28 28),Z694⟩,⟨(R Z1893 u38 38),Z5457,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R Z6454 u28 28),Z2755,Z2755⟩,⟨Z3530,Z6998,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3771,(R Z7163 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1078,(R (R Z4978 u76 76) u90 90),(R (R Z7824 u40 40) u44 44),Z1078⟩,⟨Z2143,Z5705,Z2143,Z2143⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4128 u78 78) u86 86),Z7458,(R u79 Z328 79)⟩,⟨(R Z1364 u28 28),(R Z5121 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u47 47),Z6014,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),Z6815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4738 u76 76),(R Z7575 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5356 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6290,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z747 79),Z4842,(R Z7692 u44 44),(R u79 Z747 79)⟩,⟨(R u102 Z1961 102),Z5500,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2796 102),Z6496,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3564,(R Z7056 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7341 u28 28),Z141⟩,⟨Z1154,(R Z5033 u76 76),Z1154,Z1154⟩,⟨Z2170,Z5818,Z2170,Z2170⟩,⟨(R u127 Z3049 127),(R Z6726 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4269 u86 86),(R (R Z7506 u28 28) u88 88),(R Z375 u40 40)⟩,⟨Z1447,(R Z5147 u78 78),Z1447,Z1447⟩,⟨Z2367,Z6062,Z2367,Z2367⟩,⟨Z3203,(R Z6832 u40 40),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z556 79),(R Z4760 u78 78),(R Z7633 u28 28),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5400 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6346,Z2652,Z2652⟩,⟨Z3395,(R Z6953 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z4891,(R Z7723 u44 44),(R u15 Z764 15)⟩,⟨Z1990,(R Z5525 u90 90),Z1990,Z1990⟩,⟨Z2859,Z6548,Z2859,Z2859⟩,⟨Z3617,(R (R Z7090 u44 44) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,Z7120,(R u1 Z8 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z7753 u40 40),(R u84 Z950 84)⟩,⟨Z2083,(R Z5578 u90 90),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7409 u88 88),(R u65 Z232 65)⟩,⟨(R Z1204 u20 20),(R (R Z5083 u78 78) u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2204,Z5942,Z2204,Z2204⟩,⟨Z3105,Z6776,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z415 1),(R Z4395 u90 90),(R Z7529 u88 88),(R u1 Z415 1)⟩,⟨Z1501,(R Z5316 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2525 113),Z6128,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z6860,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4800,(R Z7657 u28 28),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),(R Z5430 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6400 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,Z6983,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z7141,(R u1 Z37 1)⟩,⟨Z1023,(R Z4959 u76 76),(R (R Z7777 u40 40) u44 44),Z1023⟩,⟨Z2119,Z5646,Z2119,Z2119⟩,⟨Z2977,(R Z6656 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R Z273 u38 38),Z4048,Z7435,(R Z273 u38 38)⟩,⟨(R Z1287 u81 81),(R (R Z5103 u78 78) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6798 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z463,Z4543,(R Z7554 u88 88),Z463⟩,⟨Z1518,(R (R Z5339 u86 86) u90 90),Z1518,Z1518⟩,⟨(R u49 Z2549 49),Z6250,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z6881,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4821 u90 90),(R (R Z7680 u28 28) u44 44),(R u15 Z726 15)⟩,⟨(R u102 Z1900 102),Z5462,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2768,(R Z6464 u28 28),Z2768,Z2768⟩,⟨Z3540,Z7006,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,Z7167,(R u1 Z91 1)⟩,⟨Z1085,(R Z4991 u76 76),(R Z7830 u40 40),Z1085⟩,⟨Z2153,Z5730,Z2153,Z2153⟩,⟨Z3012,Z6706,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4136 u78 78) u90 90),Z7486,(R u79 Z340 79)⟩,⟨Z1371,(R Z5126 u78 78),Z1371,Z1371⟩,⟨Z2344,Z6022,Z2344,Z2344⟩,⟨Z3182,(R Z6819 u28 28),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4744 u76 76),(R Z7583 u44 44),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5362 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6304 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z6936,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4851,Z7696,(R u79 Z751 79)⟩,⟨(R u102 Z1965 102),Z5508,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2815 63),Z6520,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R Z7068 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3854,Z7352,(R u36 Z159 36)⟩,⟨Z1171,(R Z5040 u76 76),Z1171,Z1171⟩,⟨Z2174,Z5836,Z2174,Z2174⟩,⟨(R u127 Z3057 127),Z6733,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4288 u86 86),(R (R Z7510 u28 28) u88 88),(R Z379 u40 40)⟩,⟨Z1470,(R Z5173 u78 78),Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6070,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3211,Z6836,Z3211,Z3211⟩⟩,⟨⟨Z576,(R Z4765 u78 78),(R Z7639 u28 28),Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2661 36),(R (R Z6356 u28 28) u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3417,(R Z6957 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4897,Z7727,(R u48 (R u15 Z768 15) 48)⟩,⟨Z2004,(R Z5534 u90 90),Z2004,Z2004⟩,⟨(R Z2880 u40 40),Z6560,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,(R Z7094 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z7124,(R u65 Z19 65)⟩,⟨(R Z969 u81 81),(R (R Z4944 u76 76) u86 86),Z7757,(R Z969 u81 81)⟩,⟨Z2095,(R Z5585 u90 90),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6620,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3980 u78 78),Z7413,(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5088 u78 78) u90 90),Z1235,Z1235⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨Z3112,Z6782,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z437 65),(R Z4413 u90 90),(R (R Z7534 u44 44) u88 88),(R u65 Z437 65)⟩,⟨Z1505,(R Z5324 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2530 113),(R Z6144 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6866 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,Z4806,(R Z7664 u28 28),Z682⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6412,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3503,Z6989,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7154 u40 40),(R u1 Z44 1)⟩,⟨Z1048,(R Z4964 u76 76),(R Z7788 u44 44),Z1048⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨Z2986,Z6672,Z2986,Z2986⟩⟩,⟨⟨Z300,(R Z4064 u76 76),Z7441,Z300⟩,⟨Z1307,(R (R Z5110 u78 78) u90 90),Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u112 112),Z5996,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3149,(R Z6802 u88 88),Z3149,Z3149⟩⟩,⟨⟨Z473,Z4681,(R (R Z7559 u44 44) u88 88),Z473⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5345 u86 86),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6268 u40 40),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6889 u28 28),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4827,(R Z7684 u28 28),(R u15 Z732 15)⟩,⟨(R u102 Z1951 102),Z5487,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2778 u38 38),(R (R Z6474 u28 28) u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3546,(R Z7019 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,Z7172,(R u65 Z115 65)⟩,⟨Z1092,(R Z5004 u76 76),Z7839,Z1092⟩,⟨(R Z2159 u44 44),Z5737,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3016 u90 90),Z6713,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4169 u78 78),(R Z7495 u88 88),(R u79 Z346 79)⟩,⟨Z1390,(R Z5135 u78 78),Z1390,Z1390⟩,⟨(R u48 Z2349 48),Z6032,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3189,(R (R Z6824 u28 28) u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z518 15),(R Z4749 u76 76),Z7589,(R u15 Z518 15)⟩,⟨Z1630,(R Z5368 u86 86),Z1630,Z1630⟩,⟨(R u113 Z2624 113),Z6314,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z6943,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),Z4856,Z7709,(R u79 Z755 79)⟩,⟨(R u102 Z1970 102),(R Z5514 u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),Z6526,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z7077 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3861,Z7359,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5050 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2178,Z5845,Z2178,Z2178⟩,⟨Z3068,Z6738,Z3068,Z3068⟩⟩,⟨⟨Z390,(R Z4309 u86 86),(R (R Z7517 u44 44) u88 88),Z390⟩,⟨Z1479,(R Z5178 u78 78),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6088,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3221,(R Z6841 u40 40),Z3221,Z3221⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4785 u86 86) u90 90),(R Z7643 u28 28),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1737 u38 38),(R Z5411 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u84 Z2680 84),(R Z6364 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3433,Z6969,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4905 u76 76) u78 78) u86 86),(R Z7734 u40 40),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2010,(R Z5540 u90 90),Z2010,Z2010⟩,⟨(R Z2885 u40 40),Z6570,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3639,(R Z7108 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7128,(R u65 Z24 65)⟩,⟨(R u84 Z1004 84),(R (R Z4949 u76 76) u86 86),(R Z7761 u44 44),(R u84 Z1004 84)⟩,⟨Z2107,Z5602,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z6634 u40 40) u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z255,(R Z3993 u90 90),(R Z7425 u28 28),Z255⟩,⟨Z1260,(R Z5094 u78 78),Z1260,Z1260⟩,⟨Z2225,(R Z5973 u88 88),Z2225,Z2225⟩,⟨(R Z3119 u128 128),(R Z6788 u44 44),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4424,(R (R Z7541 u44 44) u88 88),(R u65 Z447 65)⟩,⟨Z1510,(R (R Z5328 u86 86) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),Z6873,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,Z4811,(R (R Z7670 u28 28) u40 40),Z690⟩,⟨(R u36 Z1834 36),Z5451,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),Z6440,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,(R Z6994 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R Z7158 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z4971 u76 76) u90 90),Z7795,(R (R Z1071 u81 81) u86 86)⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨Z2991,(R Z6684 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z309 15),(R Z4096 u76 76),(R Z7448 u44 44),(R u15 Z309 15)⟩,⟨(R (R Z1312 u18 18) u28 28),(R Z5115 u78 78),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨Z2300,(R Z6004 u40 40),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6806 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z481,(R (R Z4733 u76 76) u78 78),(R Z7564 u88 88),Z481⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5350 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z6282,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4835,Z7688,(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),Z5492,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2787 102),(R Z6486 u28 28),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,(R Z7029 u44 44),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7319 u88 88),(R u65 Z127 65)⟩,⟨Z1129,(R Z5009 u76 76),(R Z7848 u44 44),Z1129⟩,⟨Z2165,Z5746,Z2165,Z2165⟩,⟨(R u63 Z3025 63),Z6720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,(R (R Z4257 u86 86) u90 90),(R (R Z7502 u28 28) u88 88),Z359⟩,⟨Z1427,(R Z5141 u78 78),Z1427,Z1427⟩,⟨Z2358,(R Z6054 u28 28),Z2358,Z2358⟩,⟨Z3197,(R Z6828 u28 28),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4754 u78 78) u90 90),Z7602,(R u15 Z531 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5394 u86 86),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2635 113),(R Z6332 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z6948 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),Z4884,(R Z7716 u40 40),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),(R Z5519 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,(R Z7085 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,Z7395,(R u1 Z200 1)⟩,⟨Z1190,(R (R Z5073 u78 78) u86 86),Z1190,Z1190⟩,⟨Z2182,Z5856,Z2182,Z2182⟩,⟨(R Z3093 u28 28),Z6744,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z400 u88 88),Z4328,(R Z7521 u88 88),(R Z400 u88 88)⟩,⟨Z1483,(R Z5185 u78 78),Z1483,Z1483⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6100,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R Z3225 u128 128),Z6845,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4791 u86 86),(R (R Z7647 u28 28) u44 44),(R u15 Z619 15)⟩,⟨(R u36 Z1770 36),(R Z5418 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u84 Z2688 84),(R (R Z6376 u40 40) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3451,(R Z6974 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z917,(R (R Z4910 u76 76) u78 78),Z7739,Z917⟩,⟨Z2025,(R Z5563 u90 90),Z2025,Z2025⟩,⟨Z2897,(R Z6584 u44 44),Z2897,Z2897⟩,⟨Z3656,(R Z7112 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7117 u28 28),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R (R Z4919 u76 76) u78 78),(R Z7750 u40 40),(R Z941 u20 20)⟩,⟨(R u102 Z2060 102),(R Z5570 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2912,Z6596,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R (R Z7406 u44 44) u88 88),(R u65 Z225 65)⟩,⟨Z1198,(R (R Z5080 u78 78) u86 86),Z1198,Z1198⟩,⟨Z2188,Z5868,Z2188,Z2188⟩,⟨Z3099,Z6768,Z3099,Z3099⟩⟩,⟨⟨Z406,(R Z4389 u90 90),(R (R Z7526 u44 44) u88 88),Z406⟩,⟨Z1497,(R (R Z5313 u86 86) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6120,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),Z6854,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4797 u86 86),(R (R Z7653 u28 28) u40 40),(R u79 Z657 79)⟩,⟨Z1785,(R Z5425 u90 90),Z1785,Z1785⟩,⟨(R u49 Z2706 49),(R Z6390 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z6980 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3733,Z7134,(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z4954 u76 76),Z7766,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2113,Z5635,Z2113,Z2113⟩,⟨Z2969,(R Z6644 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R Z270 u38 38),Z4032,(R Z7432 u28 28),(R Z270 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5100 u78 78),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2237,(R Z5982 u28 28),Z2237,Z2237⟩,⟨(R u63 Z3125 63),(R Z6795 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z459,Z4527,(R (R Z7549 u40 40) u88 88),Z459⟩,⟨Z1515,(R (R Z5335 u86 86) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z6242,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6878,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,(R Z4818 u90 90),(R Z7677 u28 28),Z695⟩,⟨(R Z1894 u38 38),Z5458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2757,(R Z6456 u28 28),Z2757,Z2757⟩,⟨Z3533,Z6999,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z7164 u44 44),(R u65 Z70 65)⟩,⟨Z1079,(R Z4980 u76 76),(R (R Z7825 u40 40) u44 44),Z1079⟩,⟨Z2144,Z5706,Z2144,Z2144⟩,⟨Z3003,Z6700,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z331 79),(R Z4132 u78 78),Z7465,(R u79 Z331 79)⟩,⟨(R Z1366 u28 28),(R Z5122 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2338,Z6016,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6816,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4739 u76 76),(R Z7576 u28 28),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5358 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,(R Z6932 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),Z4846,Z7693,(R u79 Z748 79)⟩,⟨(R u102 Z1962 102),Z5502,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2801 u86 86),Z6504,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3566,Z7057,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3842,Z7343,(R u36 Z148 36)⟩,⟨Z1155,(R Z5036 u76 76),Z1155,Z1155⟩,⟨Z2171,Z5822,Z2171,Z2171⟩,⟨(R u127 Z3050 127),Z6727,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4271 u86 86),(R (R (R Z7507 u28 28) u44 44) u88 88),(R Z376 u40 40)⟩,⟨Z1452,(R Z5165 u78 78),Z1452,Z1452⟩,⟨(R Z2373 u38 38),Z6064,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,Z6833,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),(R Z4761 u78 78),(R Z7634 u28 28),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2653 36),Z6348,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3397,(R (R Z6954 u44 44) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4892,(R Z7724 u44 44),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5529 u90 90),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2872,(R Z6552 u44 44),Z2872,Z2872⟩,⟨Z3618,(R Z7091 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z7121 u40 40),(R u1 Z12 1)⟩,⟨(R u84 Z951 84),(R (R Z4939 u76 76) u86 86),(R Z7754 u44 44),(R u84 Z951 84)⟩,⟨Z2084,(R Z5579 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6612 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R Z7410 u88 88),(R u65 Z233 65)⟩,⟨(R Z1205 u20 20),(R (R Z5085 u78 78) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5954,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3106,Z6777,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z423 1),(R Z4409 u90 90),(R Z7530 u88 88),(R u1 Z423 1)⟩,⟨Z1502,(R Z5319 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6132,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z6861,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4801,(R Z7658 u28 28),(R Z669 u78 78)⟩,⟨(R Z1813 u100 100),Z5431,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6402 u28 28),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z6984,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,Z7142,(R u1 Z39 1)⟩,⟨Z1025,(R Z4960 u76 76),(R Z7778 u40 40),Z1025⟩,⟨Z2121,Z5650,Z2121,Z2121⟩,⟨Z2978,Z6660,Z2978,Z2978⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4057 u76 76) u86 86),(R Z7437 u40 40),(R u102 Z277 102)⟩,⟨Z1294,(R (R Z5104 u78 78) u90 90),Z1294,Z1294⟩,⟨Z2271,Z5990,Z2271,Z2271⟩,⟨(R u63 Z3137 63),(R (R Z6799 u40 40) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z465,Z4544,(R Z7556 u88 88),Z465⟩,⟨Z1519,(R Z5340 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2568 113),Z6256,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6882,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4823 u90 90),(R (R Z7681 u28 28) u44 44),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),Z5463,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R (R Z6466 u28 28) u40 40),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3542,Z7007,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,Z7169,(R u1 Z92 1)⟩,⟨Z1086,(R Z4994 u76 76),(R Z7831 u40 40),Z1086⟩,⟨Z2154,Z5733,Z2154,Z2154⟩,⟨(R Z3013 u90 90),Z6708,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4140 u78 78),(R (R Z7489 u28 28) u88 88),(R u79 Z341 79)⟩,⟨Z1381,(R Z5127 u78 78),Z1381,Z1381⟩,⟨Z2345,Z6024,Z2345,Z2345⟩,⟨Z3183,(R Z6820 u28 28),Z3183,Z3183⟩⟩,⟨⟨Z512,(R Z4745 u76 76),Z7584,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5365 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6306,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),Z4852,(R Z7700 u44 44),(R u79 Z752 79)⟩,⟨(R u102 Z1966 102),(R Z5509 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2826 63),Z6521,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R Z7070 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,Z7353,(R Z162 u20 20)⟩,⟨(R Z1176 u88 88),(R Z5041 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2175,Z5838,Z2175,Z2175⟩,⟨(R u127 Z3061 127),(R Z6734 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,(R Z4292 u86 86),(R (R Z7511 u28 28) u88 88),Z380⟩,⟨Z1471,(R Z5175 u78 78),Z1471,Z1471⟩,⟨(R u102 Z2391 102),Z6072,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3212,Z6837,Z3212,Z3212⟩⟩,⟨⟨(R Z586 u28 28),(R Z4766 u78 78),(R Z7640 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5407 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2664 36),(R Z6358 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3418,(R Z6958 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z792 79),Z4901,Z7729,(R u79 Z792 79)⟩,⟨Z2006,(R Z5535 u90 90),Z2006,Z2006⟩,⟨(R Z2882 u40 40),Z6562,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3633,(R Z7095 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z7125,(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z4945 u76 76) u86 86),Z7758,(R u84 (R u82 Z998 82) 84)⟩,⟨Z2096,(R Z5586 u90 90),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6624,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,(R Z3985 u86 86),Z7420,Z244⟩,⟨Z1236,(R Z5089 u78 78),Z1236,Z1236⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨Z3113,Z6783,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z440 65),(R Z4415 u90 90),(R Z7535 u88 88),(R u65 Z440 65)⟩,⟨Z1506,(R Z5325 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6867 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z686,Z4807,(R Z7665 u28 28),Z686⟩,⟨(R u36 Z1821 36),Z5441,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),(R Z6432 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z6990,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7155 u40 40),(R u65 Z62 65)⟩,⟨Z1063,(R Z4965 u76 76),(R Z7789 u44 44),Z1063⟩,⟨Z2131,Z5658,Z2131,Z2131⟩,⟨Z2988,(R Z6676 u44 44),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z302 15),(R Z4080 u76 76),Z7443,(R u15 Z302 15)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5112 u78 78) u90 90),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5998,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6803 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,Z4701,(R (R Z7560 u44 44) u88 88),Z475⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5346 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),Z6272,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z6890,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4830,(R Z7685 u28 28),(R u15 Z735 15)⟩,⟨(R u102 Z1952 102),Z5488,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2779 u38 38),(R (R Z6476 u28 28) u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3547,(R Z7020 u40 40),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R (R Z7308 u28 28) u88 88),(R u65 Z116 65)⟩,⟨Z1096,(R Z5005 u76 76),Z7841,Z1096⟩,⟨(R Z2162 u44 44),Z5740,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3017 u90 90),Z6716,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z349,(R Z4180 u78 78),(R (R Z7496 u44 44) u88 88),Z349⟩,⟨Z1392,(R Z5136 u78 78),Z1392,Z1392⟩,⟨(R u48 Z2351 48),Z6038,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3194,(R Z6825 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),(R Z4750 u76 76),Z7594,(R u15 Z519 15)⟩,⟨(R Z1631 u28 28),(R Z5370 u86 86),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2632 113),Z6316,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,Z6944,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),Z4857,(R (R Z7713 u40 40) u44 44),(R u79 Z757 79)⟩,⟨(R u102 Z1971 102),(R Z5515 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2841 127),Z6528,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,Z7079,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z7360,Z194⟩,⟨Z1184,(R Z5054 u76 76),Z1184,Z1184⟩,⟨Z2179,Z5846,Z2179,Z2179⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨Z392,(R Z4311 u86 86),(R Z7518 u88 88),Z392⟩,⟨Z1480,(R Z5180 u78 78),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6090,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3222,Z6842,Z3222,Z3222⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4786 u86 86),(R Z7644 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R u102 Z1755 102),(R Z5415 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u84 Z2682 84),(R Z6366 u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3434,(R Z6971 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4906 u76 76) u78 78),(R Z7736 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2013,(R Z5541 u90 90),Z2013,Z2013⟩,⟨Z2886,(R Z6574 u40 40),Z2886,Z2886⟩,⟨Z3641,(R Z7109 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7130 u40 40),(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),(R (R Z4950 u76 76) u86 86),(R Z7762 u44 44),(R u84 Z1005 84)⟩,⟨Z2108,Z5605,Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z6636 u40 40) u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,(R Z3995 u90 90),(R Z7426 u28 28),Z258⟩,⟨Z1273,(R Z5095 u78 78),Z1273,Z1273⟩,⟨Z2229,(R Z5974 u88 88),Z2229,Z2229⟩,⟨(R Z3120 u128 128),Z6790,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4428,(R Z7543 u88 88),(R u65 Z449 65)⟩,⟨Z1511,(R (R Z5329 u86 86) u90 90),Z1511,Z1511⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6160,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3259 127),(R Z6874 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,Z4812,(R (R Z7671 u28 28) u40 40),Z691⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5452,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,Z6995,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z7159,(R u65 Z66 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z4972 u76 76) u90 90),Z7805,(R (R Z1072 u81 81) u86 86)⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨Z2992,(R Z6688 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z315 15),(R Z4109 u76 76),Z7450,(R u15 Z315 15)⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5116 u78 78),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6807,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z483,(R (R Z4735 u76 76) u86 86),(R Z7565 u88 88),Z483⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R Z5351 u86 86),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6284,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,(R Z6896 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4836,Z7689,(R u79 Z744 79)⟩,⟨(R u102 Z1958 102),Z5493,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,(R Z6488 u28 28),Z2790,Z2790⟩,⟨Z3559,Z7031,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7320 u28 28),(R u65 Z129 65)⟩,⟨Z1130,(R Z5010 u76 76),Z7850,Z1130⟩,⟨Z2166,Z5750,Z2166,Z2166⟩,⟨(R u63 Z3031 63),Z6721,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,(R (R Z4259 u86 86) u90 90),(R (R Z7503 u28 28) u88 88),Z365⟩,⟨(R u84 Z1429 84),(R Z5143 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2360 48),(R Z6056 u28 28),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3199,Z6829,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R Z4755 u78 78),(R Z7624 u44 44),(R u79 Z550 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5395 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2636 113),Z6334,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z6949 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),Z4886,(R Z7717 u40 40),(R u15 Z761 15)⟩,⟨(R u102 Z1976 102),(R Z5520 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7086 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R (R Z7399 u28 28) u88 88),(R u1 Z201 1)⟩,⟨Z1191,(R (R (R Z5074 u78 78) u86 86) u90 90),Z1191,Z1191⟩,⟨Z2183,Z5860,Z2183,Z2183⟩,⟨(R (R Z3094 u28 28) u44 44),Z6745,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z402 u88 88),Z4352,(R Z7522 u88 88),(R Z402 u88 88)⟩,⟨Z1490,(R Z5186 u78 78),Z1490,Z1490⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6106,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3226 u128 128),Z6846,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4792 u86 86),(R Z7648 u28 28),(R u15 Z621 15)⟩,⟨(R u36 Z1771 36),(R Z5419 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2691 84),(R Z6380 u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3452,(R (R Z6975 u28 28) u40 40),Z3452,Z3452⟩⟩,⟨⟨Z935,(R (R Z4913 u76 76) u78 78),Z7740,Z935⟩,⟨Z2027,(R Z5564 u90 90),Z2027,Z2027⟩,⟨(R (R Z2907 u88 88) u128 128),Z6588,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3661,(R (R Z7113 u28 28) u44 44),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z7118,(R u1 Z6 1)⟩,⟨(R u84 Z948 84),(R (R Z4920 u76 76) u78 78),(R Z7751 u40 40),(R u84 Z948 84)⟩,⟨(R u102 Z2072 102),(R Z5571 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z7407 u88 88),(R u65 Z226 65)⟩,⟨Z1202,(R (R Z5081 u78 78) u86 86),Z1202,Z1202⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z3100,Z6769,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),(R Z4392 u90 90),(R Z7527 u88 88),(R u1 Z411 1)⟩,⟨Z1499,(R Z5314 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6122 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6855,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4798 u86 86),(R (R Z7655 u28 28) u44 44),(R u79 Z658 79)⟩,⟨Z1791,(R Z5428 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z6392 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,(R Z6981 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7135,Z35⟩,⟨(R u84 Z1016 84),(R Z4955 u76 76),Z7767,(R u84 Z1016 84)⟩,⟨Z2115,Z5640,Z2115,Z2115⟩,⟨Z2972,(R Z6648 u40 40),Z2972,Z2972⟩⟩,⟨⟨(R Z271 u38 38),Z4040,(R Z7433 u28 28),(R Z271 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5101 u78 78),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2238,(R Z5984 u28 28),Z2238,Z2238⟩,⟨(R u63 Z3126 63),(R Z6796 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z460,Z4532,(R (R Z7551 u40 40) u88 88),Z460⟩,⟨Z1516,(R (R Z5337 u86 86) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6246 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z6879,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,(R Z4819 u90 90),(R (R Z7678 u28 28) u44 44),Z696⟩,⟨(R Z1896 u38 38),Z5459,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R Z6458 u28 28),Z2764,Z2764⟩,⟨Z3536,Z7000,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3774,(R Z7165 u44 44),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1080,(R Z4984 u76 76),(R Z7827 u40 40),Z1080⟩,⟨Z2145,Z5725,Z2145,Z2145⟩,⟨Z3005,Z6702,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4133 u78 78) u90 90),(R Z7471 u40 40),(R u79 Z334 79)⟩,⟨Z1369,(R Z5124 u78 78),Z1369,Z1369⟩,⟨Z2342,Z6018,Z2342,Z2342⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4740 u76 76),(R Z7577 u28 28),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5360 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6294 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z6934 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),Z4847,Z7694,(R u79 Z749 79)⟩,⟨(R u102 Z1963 102),Z5506,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2806,Z6512,Z2806,Z2806⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3847,Z7349,(R u36 Z150 36)⟩,⟨Z1167,(R Z5037 u76 76),Z1167,Z1167⟩,⟨Z2172,Z5831,Z2172,Z2172⟩,⟨(R u127 Z3051 127),Z6728,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4272 u86 86),(R (R Z7508 u28 28) u88 88),(R Z377 u40 40)⟩,⟨Z1454,(R Z5167 u78 78),Z1454,Z1454⟩,⟨(R u102 Z2379 102),Z6066,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3209,(R Z6834 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z4762 u78 78),(R (R Z7636 u28 28) u40 40),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2655 36),(R Z6350 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3399,(R Z6955 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),Z4895,(R Z7725 u44 44),(R u15 Z766 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5530 u90 90),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2874,Z6556,Z2874,Z2874⟩,⟨Z3619,(R Z7092 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3688,Z7122,(R u1 Z15 1)⟩,⟨(R u84 Z952 84),(R (R Z4940 u76 76) u86 86),Z7755,(R u84 Z952 84)⟩,⟨Z2089,(R Z5580 u90 90),Z2089,Z2089⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7411 u28 28),(R u65 Z237 65)⟩,⟨(R Z1207 u20 20),(R (R Z5086 u78 78) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5956,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3107,(R Z6779 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),(R Z4411 u90 90),(R (R Z7532 u40 40) u88 88),(R u1 Z426 1)⟩,⟨Z1503,(R Z5320 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6864 u40 40) u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z676,Z4802,(R Z7659 u28 28),Z676⟩,⟨(R Z1814 u100 100),Z5432,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6404 u28 28),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R Z6985 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7151,(R u1 Z40 1)⟩,⟨Z1044,(R Z4961 u76 76),(R Z7779 u40 40),Z1044⟩,⟨Z2122,Z5651,Z2122,Z2122⟩,⟨Z2981,Z6664,Z2981,Z2981⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4059 u76 76) u86 86),(R Z7439 u44 44),(R u102 Z286 102)⟩,⟨Z1295,(R (R Z5107 u78 78) u90 90),Z1295,Z1295⟩,⟨(R (R Z2289 u100 100) u112 112),Z5992,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u63 Z3139 63),(R Z6800 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z471,Z4548,(R (R Z7557 u44 44) u88 88),Z471⟩,⟨Z1520,(R Z5341 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6260,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6883,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4824 u90 90),(R Z7682 u28 28),(R u15 Z728 15)⟩,⟨(R u102 Z1906 102),Z5481,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2776 u38 38),(R (R Z6468 u28 28) u40 40),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R (R Z7017 u40 40) u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7170,(R u1 Z100 1)⟩,⟨Z1090,(R Z4995 u76 76),(R Z7833 u44 44),Z1090⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨(R Z3014 u90 90),Z6710,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4161 u78 78),(R Z7490 u88 88),(R u79 Z343 79)⟩,⟨Z1382,(R Z5130 u78 78),Z1382,Z1382⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨Z3185,(R Z6821 u28 28),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z513 15),(R Z4746 u76 76),Z7585,(R u15 Z513 15)⟩,⟨Z1606,(R Z5366 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,(R Z6939 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4853,Z7702,(R u79 Z753 79)⟩,⟨(R u102 Z1967 102),(R Z5510 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2834 127),Z6522,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,Z7071,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3859,(R Z7355 u40 40),(R u84 Z173 84)⟩,⟨(R Z1177 u88 88),(R Z5044 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2176,Z5840,Z2176,Z2176⟩,⟨(R u127 Z3062 127),(R Z6736 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z383,(R Z4304 u86 86),(R Z7512 u88 88),Z383⟩,⟨Z1473,(R Z5176 u78 78),Z1473,Z1473⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z6076 u40 40),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3213,Z6838,Z3213,Z3213⟩⟩,⟨⟨(R Z587 u44 44),(R Z4767 u78 78),(R Z7641 u28 28),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5409 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6360 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3420,(R Z6959 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z4902,Z7730,(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z2007,(R Z5537 u90 90),Z2007,Z2007⟩,⟨(R Z2883 u40 40),Z6564,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3635,(R Z7102 u44 44),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7126,(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4946 u76 76) u86 86),(R Z7759 u44 44),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2104,Z5591,Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z3987 u86 86),(R Z7423 u28 28),Z247⟩,⟨Z1248,(R Z5090 u78 78),Z1248,Z1248⟩,⟨Z2223,Z5970,Z2223,Z2223⟩,⟨Z3117,Z6784,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z441 65),(R Z4416 u90 90),(R Z7536 u88 88),(R u65 Z441 65)⟩,⟨Z1507,(R Z5326 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z6152 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6868 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,Z4808,(R (R Z7667 u28 28) u40 40),Z688⟩,⟨(R u36 Z1822 36),Z5442,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z6436,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z6991,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7156 u40 40),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z4967 u76 76) u90 90),Z7791,Z1064⟩,⟨Z2133,Z5660,Z2133,Z2133⟩,⟨Z2989,(R Z6678 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z305 15),(R Z4089 u76 76),Z7444,(R u15 Z305 15)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5113 u78 78) u90 90),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6000,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6804 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z476,Z4708,(R Z7561 u88 88),Z476⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5347 u86 86),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2573 113),(R Z6276 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6891,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4831,(R Z7686 u28 28),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1953 102),Z5489,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2781,(R Z6480 u28 28),Z2781,Z2781⟩,⟨Z3551,Z7026,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7310 u88 88),(R u65 Z117 65)⟩,⟨Z1100,(R Z5006 u76 76),(R Z7845 u44 44),Z1100⟩,⟨Z2163,Z5741,Z2163,Z2163⟩,⟨Z3018,(R Z6717 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4184 u78 78),(R Z7498 u88 88),Z353⟩,⟨Z1393,(R Z5137 u78 78),Z1393,Z1393⟩,⟨(R u48 Z2352 48),Z6040,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3195,(R Z6826 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4752 u78 78) u86 86),Z7595,(R u15 Z524 15)⟩,⟨Z1644,(R Z5371 u86 86),Z1644,Z1644⟩,⟨(R u113 Z2633 113),Z6320,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,(R Z6946 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4858,(R Z7714 u40 40),Z758⟩,⟨(R u102 Z1972 102),(R Z5516 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2846 127),Z6532,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3594,(R (R Z7083 u28 28) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,Z7361,(R u1 Z195 1)⟩,⟨Z1185,(R Z5055 u76 76),Z1185,Z1185⟩,⟨Z2180,Z5850,Z2180,Z2180⟩,⟨Z3073,Z6742,Z3073,Z3073⟩⟩,⟨⟨Z394,(R Z4312 u86 86),(R Z7519 u88 88),Z394⟩,⟨Z1481,(R Z5181 u78 78),Z1481,Z1481⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6092,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3223,(R Z6843 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4787 u86 86),(R (R Z7645 u28 28) u40 40),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1762 u100 100),(R Z5416 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,(R Z6370 u88 88),Z2684,Z2684⟩,⟨Z3436,(R Z6972 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R (R Z4907 u76 76) u78 78) u90 90),Z7737,(R u84 (R u82 Z906 82) 84)⟩,⟨Z2015,(R Z5559 u90 90),Z2015,Z2015⟩,⟨Z2888,(R Z6576 u40 40),Z2888,Z2888⟩,⟨Z3642,(R Z7110 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7131,(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),(R (R Z4951 u76 76) u86 86),Z7763,(R u84 Z1006 84)⟩,⟨Z2109,Z5606,Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R Z6638 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,(R Z3996 u90 90),(R (R Z7429 u28 28) u44 44),Z261⟩,⟨Z1274,(R Z5096 u78 78),Z1274,Z1274⟩,⟨Z2230,(R Z5976 u88 88),Z2230,Z2230⟩,⟨(R Z3122 u128 128),Z6791,(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4452,(R Z7545 u88 88),(R u65 Z450 65)⟩,⟨Z1512,(R (R Z5332 u86 86) u90 90),Z1512,Z1512⟩,⟨Z2541,Z6164,Z2541,Z2541⟩,⟨(R u127 Z3260 127),(R Z6875 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,(R Z4813 u90 90),(R (R Z7672 u28 28) u40 40),Z692⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5453,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2750,(R Z6450 u28 28),Z2750,Z2750⟩,⟨Z3524,(R Z6996 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3765,Z7160,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z4976 u76 76) u90 90),Z7812,(R (R Z1074 u81 81) u86 86)⟩,⟨Z2141,Z5690,Z2141,Z2141⟩,⟨Z2994,Z6690,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z318 15),(R Z4111 u76 76),Z7451,(R u15 Z318 15)⟩,⟨Z1341,(R Z5119 u78 78),Z1341,Z1341⟩,⟨Z2315,(R Z6010 u44 44),Z2315,Z2315⟩,⟨(R u127 Z3163 127),Z6808,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R Z4736 u76 76),(R Z7566 u88 88),Z484⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6286,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4837,(R Z7690 u40 40),(R u79 Z745 79)⟩,⟨(R u102 Z1959 102),Z5496,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),(R Z6492 u28 28),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3561,Z7034,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7333 u28 28),(R u65 Z130 65)⟩,⟨Z1135,(R Z5011 u76 76),Z7852,Z1135⟩,⟨Z2168,Z5751,Z2168,Z2168⟩,⟨(R u63 Z3037 63),Z6722,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z370,(R (R Z4260 u86 86) u90 90),(R (R Z7504 u28 28) u88 88),Z370⟩,⟨(R u84 Z1438 84),(R Z5145 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2361 48),Z6058,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3200,Z6830,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),(R Z4756 u78 78),Z7630,(R u79 Z551 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5396 u86 86),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3393,(R Z6950 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4887,Z7720,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1977,(R Z5521 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,(R (R Z7088 u40 40) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3869,(R Z7400 u88 88),(R u1 Z206 1)⟩,⟨Z1192,(R (R Z5075 u78 78) u86 86),Z1192,Z1192⟩,⟨Z2184,Z5861,Z2184,Z2184⟩,⟨(R (R Z3095 u28 28) u44 44),Z6746,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z403 u88 88),Z4364,(R Z7523 u88 88),(R Z403 u88 88)⟩,⟨Z1491,(R Z5190 u78 78),Z1491,Z1491⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6110,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3227 u128 128),Z6847,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4793 u86 86),(R Z7649 u28 28),(R u15 Z622 15)⟩,⟨(R u36 Z1772 36),(R Z5420 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2694 u100 100),(R (R Z6384 u44 44) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,(R (R Z6977 u28 28) u44 44),Z3454,Z3454⟩⟩,⟨⟨Z937,(R (R Z4914 u76 76) u78 78),Z7745,Z937⟩,⟨Z2028,(R Z5565 u90 90),Z2028,Z2028⟩,⟨(R (R Z2909 u88 88) u128 128),Z6590,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3665,(R Z7114 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,Z7119,(R u1 Z7 1)⟩,⟨(R u84 Z949 84),(R (R Z4937 u76 76) u86 86),(R Z7752 u40 40),(R u84 Z949 84)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5575 u90 90),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2921 49),(R Z6604 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R Z7408 u88 88),(R u65 Z227 65)⟩,⟨(R Z1203 u20 20),(R (R Z5082 u78 78) u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2203,(R Z5934 u44 44),Z2203,Z2203⟩,⟨Z3101,(R Z6774 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),(R Z4393 u90 90),(R Z7528 u88 88),(R u1 Z414 1)⟩,⟨Z1500,(R Z5315 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6124 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),(R Z6858 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4799 u90 90),(R Z7656 u28 28),(R u79 Z659 79)⟩,⟨Z1808,(R Z5429 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R Z6398 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,Z6982,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,Z7136,(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4958 u76 76),Z7768,(R (R u84 Z1021 84) u88 88)⟩,⟨Z2116,Z5644,Z2116,Z2116⟩,⟨Z2976,(R Z6652 u40 40),Z2976,Z2976⟩⟩,⟨⟨(R Z272 u38 38),Z4044,Z7434,(R Z272 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5102 u78 78) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z6797 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z462,Z4541,(R Z7553 u88 88),Z462⟩,⟨Z1517,(R (R Z5338 u86 86) u90 90),Z1517,Z1517⟩,⟨(R u49 Z2547 49),(R Z6248 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6880,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z697,(R Z4820 u90 90),(R (R Z7679 u28 28) u44 44),Z697⟩,⟨(R u102 Z1899 102),Z5461,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2766,(R Z6460 u28 28),Z2766,Z2766⟩,⟨Z3538,(R Z7004 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7166 u44 44),Z88⟩,⟨Z1084,(R Z4988 u76 76),(R Z7828 u40 40),Z1084⟩,⟨Z2146,Z5729,Z2146,Z2146⟩,⟨Z3008,Z6704,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4135 u78 78) u90 90),(R Z7480 u44 44),(R u79 Z335 79)⟩,⟨Z1370,(R Z5125 u78 78),Z1370,Z1370⟩,⟨Z2343,Z6020,Z2343,Z2343⟩,⟨Z3177,(R Z6818 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4743 u76 76),Z7578,(R (R Z510 u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6302 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4848,Z7695,(R u79 Z750 79)⟩,⟨(R u102 Z1964 102),Z5507,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2814 63),(R Z6516 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3574,Z7066,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3848,Z7350,(R u36 Z156 36)⟩,⟨Z1168,(R Z5039 u76 76),Z1168,Z1168⟩,⟨Z2173,Z5835,Z2173,Z2173⟩,⟨(R u127 Z3056 127),Z6729,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4284 u86 86),(R (R Z7509 u28 28) u88 88),(R Z378 u40 40)⟩,⟨Z1468,(R Z5170 u78 78),Z1468,Z1468⟩,⟨Z2380,Z6068,Z2380,Z2380⟩,⟨Z3210,Z6835,Z3210,Z3210⟩⟩,⟨⟨Z567,(R Z4763 u78 78),(R (R Z7638 u28 28) u44 44),Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5405 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R (R Z6354 u28 28) u88 88),Z2658,Z2658⟩,⟨Z3412,(R Z6956 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4896,(R Z7726 u44 44),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5531 u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2877,Z6558,Z2877,Z2877⟩,⟨Z3620,(R Z7093 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R Z7123 u44 44),(R u1 Z18 1)⟩,⟨Z960,(R (R Z4941 u76 76) u86 86),Z7756,Z960⟩,⟨Z2090,(R Z5584 u90 90),Z2090,Z2090⟩,⟨(R u113 Z2943 113),Z6618,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),Z7412,(R u65 Z238 65)⟩,⟨(R Z1208 u20 20),(R (R Z5087 u78 78) u86 86),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨Z3111,(R Z6781 u28 28),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z434 65),(R Z4412 u90 90),(R Z7533 u88 88),(R u65 Z434 65)⟩,⟨Z1504,(R Z5321 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6140,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6865 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z680,Z4805,(R (R Z7662 u28 28) u44 44),Z680⟩,⟨(R Z1815 u100 100),Z5436,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z6410,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R Z6987 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7153 u40 40) u44 44),(R u1 Z42 1)⟩,⟨Z1046,(R Z4963 u76 76),(R Z7787 u44 44),Z1046⟩,⟨Z2125,Z5655,Z2125,Z2125⟩,⟨Z2984,Z6668,Z2984,Z2984⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4060 u76 76) u86 86),Z7440,(R (R Z294 u78 78) u86 86)⟩,⟨Z1298,(R (R Z5108 u78 78) u90 90),Z1298,Z1298⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5994,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4661,(R (R Z7558 u44 44) u88 88),Z472⟩,⟨Z1530,(R Z5344 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2570 113),Z6264,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6887 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4825 u90 90),(R Z7683 u28 28),(R u15 Z731 15)⟩,⟨Z1923,Z5486,Z1923,Z1923⟩,⟨(R Z2777 u38 38),(R Z6472 u28 28),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3545,(R Z7018 u40 40),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,Z7171,(R u1 Z104 1)⟩,⟨Z1091,(R Z4999 u76 76),(R Z7836 u44 44),Z1091⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R Z3015 u90 90),Z6712,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4163 u78 78),(R Z7491 u88 88),(R u79 Z344 79)⟩,⟨Z1389,(R Z5131 u78 78),Z1389,Z1389⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3188,(R (R Z6822 u28 28) u40 40),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R Z4748 u76 76),Z7588,(R u15 Z517 15)⟩,⟨(R Z1629 u28 28),(R Z5367 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2623 113),Z6312,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3359,(R Z6941 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),Z4854,Z7703,(R u79 Z754 79)⟩,⟨(R u102 Z1969 102),(R Z5513 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),Z6524,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,Z7072,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3860,(R Z7357 u44 44),(R u84 Z179 84)⟩,⟨(R Z1179 u88 88),(R Z5048 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨(R u127 Z3063 127),Z6737,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z386,(R Z4308 u86 86),(R (R Z7515 u40 40) u88 88),Z386⟩,⟨Z1478,(R Z5177 u78 78),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6084 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z6839,Z3220,Z3220⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4784 u86 86),(R Z7642 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨Z1712,(R Z5410 u86 86),Z1712,Z1712⟩,⟨Z2678,(R Z6362 u88 88),Z2678,Z2678⟩,⟨Z3432,Z6968,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4903,Z7731,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2009,(R Z5539 u90 90),Z2009,Z2009⟩,⟨(R Z2884 u40 40),Z6568,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3637,(R Z7107 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7127,(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z4947 u76 76) u86 86),(R Z7760 u44 44),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2105,Z5601,Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6632 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,(R Z3988 u86 86),(R Z7424 u28 28),Z249⟩,⟨Z1259,(R Z5091 u78 78),Z1259,Z1259⟩,⟨Z2224,Z5972,Z2224,Z2224⟩,⟨(R Z3118 u128 128),(R Z6786 u40 40),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4420 u90 90),(R Z7538 u88 88),(R u65 Z446 65)⟩,⟨Z1508,(R (R Z5327 u86 86) u90 90),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6156,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6872,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4810,(R (R (R Z7668 u28 28) u40 40) u44 44),Z689⟩,⟨(R u36 Z1828 36),Z5443,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z6992,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R Z7157 u40 40),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z4968 u76 76) u90 90),Z7794,(R (R Z1070 u81 81) u86 86)⟩,⟨Z2134,Z5661,Z2134,Z2134⟩,⟨Z2990,(R Z6680 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z308 15),(R Z4091 u76 76),(R Z7446 u40 40),(R u15 Z308 15)⟩,⟨(R Z1311 u28 28),(R (R Z5114 u78 78) u90 90),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2295,(R Z6002 u40 40),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6805 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4724,(R Z7563 u88 88),Z478⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5349 u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6280,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,(R Z6894 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4832,(R Z7687 u28 28),(R u79 Z742 79)⟩,⟨(R u102 Z1954 102),Z5491,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2782 102),(R Z6484 u28 28),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3553,(R Z7028 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7317 u88 88),(R u65 Z118 65)⟩,⟨(R Z1101 u18 18),(R Z5007 u76 76),(R Z7847 u44 44),(R Z1101 u18 18)⟩,⟨Z2164,Z5744,Z2164,Z2164⟩,⟨(R u63 Z3024 63),(R Z6719 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z356,(R Z4256 u86 86),(R (R Z7501 u28 28) u88 88),Z356⟩,⟨(R u84 Z1425 84),(R Z5140 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2355,Z6042,Z2355,Z2355⟩,⟨Z3196,(R Z6827 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z525 15),(R Z4753 u78 78),Z7596,(R u15 Z525 15)⟩,⟨(R Z1653 u88 88),(R Z5372 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),Z6328,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R (R Z6947 u28 28) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),Z4881,(R Z7715 u40 40),(R u15 Z759 15)⟩,⟨(R u102 Z1973 102),(R Z5518 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2847 127),Z6534,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,(R Z7084 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3864,Z7367,(R u1 Z199 1)⟩,⟨Z1186,(R Z5056 u76 76),Z1186,Z1186⟩,⟨Z2181,Z5851,Z2181,Z2181⟩,⟨(R Z3092 u44 44),(R Z6743 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z397,(R Z4316 u90 90),(R Z7520 u88 88),Z397⟩,⟨Z1482,(R Z5184 u78 78),Z1482,Z1482⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6096,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3224 u128 128),Z6844,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z618,(R Z4788 u86 86),(R Z7646 u28 28),Z618⟩,⟨Z1765,(R Z5417 u86 86),Z1765,Z1765⟩,⟨(R u84 Z2686 84),(R Z6372 u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3437,(R Z6973 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4908 u76 76) u78 78),Z7738,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2024,(R Z5561 u90 90),Z2024,Z2024⟩,⟨Z2891,Z6580,Z2891,Z2891⟩,⟨Z3654,(R (R Z7111 u28 28) u40 40),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7132 u44 44),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4952 u76 76) u90 90),Z7764,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2110,Z5607,Z2110,Z2110⟩,⟨Z2961,(R Z6640 u40 40),Z2961,Z2961⟩⟩,⟨⟨Z268,Z4000,(R Z7430 u28 28),Z268⟩,⟨Z1280,(R Z5097 u78 78),Z1280,Z1280⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R Z3123 u128 128),(R Z6793 u88 88),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R (R (R Z7547 u40 40) u44 44) u88 88),(R u65 Z452 65)⟩,⟨Z1513,(R (R Z5333 u86 86) u90 90),Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),(R Z6876 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,(R Z4814 u90 90),(R (R Z7673 u28 28) u44 44),Z693⟩,⟨Z1871,Z5456,Z1871,Z1871⟩,⟨Z2753,(R Z6452 u28 28),Z2753,Z2753⟩,⟨Z3525,Z6997,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z7162,(R u65 Z68 65)⟩,⟨(R Z1075 u81 81),(R (R Z4977 u76 76) u90 90),(R Z7821 u40 40),(R Z1075 u81 81)⟩,⟨Z2142,Z5699,Z2142,Z2142⟩,⟨Z2997,Z6692,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),Z7452,(R u15 Z320 15)⟩,⟨(R Z1363 u28 28),(R Z5120 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u47 47),(R Z6012 u44 44),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),Z6812,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4737 u76 76) u90 90),(R Z7567 u28 28),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5355 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6288,Z2594,Z2594⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),Z4838,Z7691,(R u79 Z746 79)⟩,⟨(R u102 Z1960 102),Z5497,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),Z6494,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3563,Z7035,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R (R Z7338 u28 28) u44 44),Z139⟩,⟨Z1153,(R Z5029 u76 76),Z1153,Z1153⟩,⟨Z2169,Z5752,Z2169,Z2169⟩,⟨(R u127 Z3045 127),(R Z6724 u40 40),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z374,(R Z4264 u86 86),(R (R (R Z7505 u28 28) u40 40) u88 88),Z374⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5146 u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2364 48),Z6060,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3201,Z6831,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4757 u78 78),Z7631,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5398 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6340,Z2647,Z2647⟩,⟨Z3394,(R (R Z6952 u40 40) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),Z4888,Z7722,(R u15 Z763 15)⟩,⟨Z1989,(R Z5524 u90 90),Z1989,Z1989⟩,⟨Z2855,(R Z6544 u40 40),Z2855,Z2855⟩,⟨Z3616,(R Z7089 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R Z7401 u88 88),(R u1 Z213 1)⟩,⟨Z1196,(R (R Z5076 u78 78) u86 86),Z1196,Z1196⟩,⟨Z2186,Z5866,Z2186,Z2186⟩,⟨(R (R Z3096 u28 28) u44 44),Z6747,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4368,(R (R Z7524 u40 40) u88 88),(R Z404 u88 88)⟩,⟨Z1495,(R Z5191 u78 78),Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3229 u128 128),(R Z6849 u40 40),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4794 u86 86),(R Z7650 u28 28),(R u15 Z634 15)⟩,⟨(R u36 Z1774 36),(R Z5423 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2700,(R Z6386 u88 88),Z2700,Z2700⟩,⟨Z3455,(R Z6978 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4916 u76 76) u78 78),Z7746,(R Z939 u20 20)⟩,⟨Z2029,(R Z5567 u90 90),Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u128 128),Z6592,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3666,(R Z7115 u28 28),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39623 ok39623)
