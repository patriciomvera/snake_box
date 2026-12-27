import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 9003002015344788996178) (lf 57349)) (node (lf 90068884532266470469812234) (lf 7379517370382741323804) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 1080981565829988416) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399366828) (lf 127552476479496) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 810742495222071340) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 16912449656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 1044943972181000204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626131) (lf 12483584058) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624059232307) (lf 102266258800686) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839366271999406669852) (lf 1004413777510744084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975724) (lf 111062620389426) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120956816408724) (lf 702640711002193936) (lf 120956816408724) (lf 120956816408724)) (node (lf 125357748953282) (lf 963870381587464246) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 882806686598266936) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 900805692213428252) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174932113) (lf 138551887888456) (lf 16174932113) (lf 16174932113)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 774708756574732316) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 102266124582956) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 123153356161108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 945837291111677972) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 131954482479168) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 837768492375031860) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 12819251250) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 13153894460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 819734305072136208) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 8265042167208377647162) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 1062958370959122502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375401) (lf 9002956965054864048184) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 113260167282716) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 981894677983346760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 1062924286098604040) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 819749701120606252) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 7600959372857044434988) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 12818907144) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615707) (lf 990873288056700948) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165808402568) (lf 13826023502) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570810909) (lf 113261777895476) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 14966931530) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 13288276038) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 123154966773776) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 102262635135034) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1099000918718709842) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 1098993765584617532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 963856090218020892) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 16107044948) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 720908) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 98966985769012) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8043708252224643252268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 122606686879756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 129753513033766) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 102266795671606) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 16376127604) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 129757136912476) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 8855211860285916020764) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 13825065024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 7305577260705321746440) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 1044942872669519940) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3293523) (lf 1098999263142838360) (lf 155659)) (node (lf 102815948431499) (lf 8264961085922410414108) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893198023) (lf 123153356161088) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 828737102253850632) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 8043591158634331406380) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106587207) (lf 8043744299713359953998) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706416615604) (lf 127550328864780) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626117) (lf 1135009371618508858) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 109962840309806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 122605479329812) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 129754318340146) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778273) (lf 9297861653864642740240) (lf 778273) (lf 778273)) (node (lf 125357547602052) (lf 1135007169977974838) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1062950674377441336) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 981870486714056732) (lf 15906218155) (lf 15906218155)) (node (lf 16175079569) (lf 963880277192114248) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 7748524298456525225992) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 89620667170844) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950764785684) (lf 8855274919476792344620) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526426882133) (lf 8265123247394833252438) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 7748515297854340235284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 900818886352961588) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 14966784056) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 720956) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 963849490866372624) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 12482936890) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121098345) (lf 122609103208522) (lf 8121098345) (lf 8121098345)) (node (lf 3522857) (lf 8707908139066776682552) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 123155772080156) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 1080973869785677896) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974505) (lf 8707908112678497615880) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 900827139401121836) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 8855337969871575646252) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 891787499385962504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 9003001981259928535060) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 131953475846196) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1564760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 115462277578826) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813457) (lf 963849490866536464) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 9298167921729048674362) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 129749620613208) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1044956066809086012) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 8855446047466539712540) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 123159664394326) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 16375513100) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 1008900880974118956) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 122609640030220) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 107763548586026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 119857706909780) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 100061195796534) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 93464864194602) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 134156257230956) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 95667980976156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 15033172032) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 8559955857719852957704) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293511) (lf 9003002007648207601732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 7379535384781250838556) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 138546787582016) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 882780298319200264) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 819749694476828716) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 981902372551442516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 107762072190996) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659603) (lf 548928) (lf 5838659603) (lf 5838659603)) (node (lf 138001260044443) (lf 123156980039726) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 1062930883168428052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 108863999754296) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 8264916043329066860560) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 102260219052090) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 1099000917779185732) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 882806687940509752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 1134992876326354972) (lf 61026049810471) (lf 61026049810471)) (node (lf 131956429406352) (lf 109959216529480) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723048) (lf 8707754990291166740488) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 89620667334684) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 11543248940) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287332425) (lf 1008926171352268890) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950943288) (lf 9002893894868871446548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805747849) (lf 1008916274136809507) (lf 10805747849) (lf 10805747849)) (node (lf 35738221977645) (lf 1080962874132135988) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695256) (lf 13154902084) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056415) (lf 16375513148) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 109960827043856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 131953878499386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1099000918181838922) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 107758045659196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3260781) (lf 10134560903) (lf 10134560903)) (node (lf 16174669997) (lf 7896134290838605381660) (lf 16174669997) (lf 16174669997)) (node (lf 981902380672499858) (lf 119860592590926) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 1062930883167813644) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 11543412780) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 74773166751752) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 101166210285606) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 15033172003) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 9298086853637220974644) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 14764728412) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 120960372670546) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 6641602571436743295004) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 13422362688) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 1062970465587028060) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 92487031319405306755432466) (lf 9298239962830412316700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076821) (lf 123159932829786) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 1044936275599491084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 100066497396790) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 8265105209906579554348) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 14966489108) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 120957688315946) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 1008923977362178134) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 107758515421244) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 91265371176998) (lf 3227913) (lf 3227913))) (node (node (lf 7046750217) (lf 810733699129049116) (lf 7046750217) (lf 7046750217)) (node (lf 129207314800843) (lf 113255335444544) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639725) (lf 101164197019656) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244363) (lf 8560235114981610897478) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 8264979100320919928860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174932169) (lf 119860189937736) (lf 16174932169) (lf 16174932169)) (node (lf 16175194287) (lf 1044909887320457224) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 8264961094718503436332) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 1135024762163740756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 123151745286179) (lf 1237139) (lf 1237139)) (node (lf 1126004372998013082) (lf 819754093865517108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 14966636582) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 120958627840056) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 810727103401459728) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 102262634971194) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 108858027212870) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 8560181064089500958776) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 8265042150715703230492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 8855401035659521736776) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 8117513223126915891208) (lf 16175194345) (lf 16175194345))) (node (node (lf 18143082815497) (lf 1080953531236483100) (lf 18143082815497) (lf 18143082815497)) (node (lf 1098979476296319124) (lf 1080958476085624876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103972048137830297584173128) (lf 1135030259722158176) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955257345633878072) (lf 945837291514511380) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 828750302433935496) (lf 1135017070347386952) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723839311917) (lf 7896107282434980642868) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 13288333382) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 120959433146436) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 900799098364952592) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 7896134307331279798330) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 1004423677276291154) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 108857557303356) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 16107552940) (lf 1008892084881096732) (lf 16107552940) (lf 16107552940)) (node (lf 51133264076883) (lf 138552290541646) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 491532) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 131952938975276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 122605478772748) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 115459861659686) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1080962874132299828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 15571083368) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 15570108504) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691372583) (lf 94568469331996) (lf 3691372583) (lf 3691372583)) (node (lf 128106595147913) (lf 1008916274136809536) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 882780298318807048) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 8117513256112264724548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3473785) (lf 1812045835) (lf 1812045835)) (node (lf 133602945179827) (lf 8264925065921484406828) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 15033368672) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389332) (lf 107758045659148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 1008906383028650038) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 1008900882584829996) (lf 12416639157) (lf 12416639157)) (node (lf 53332555767837) (lf 1004410478975811604) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 101167015591986) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87971467575444) (lf 123156242038880) (lf 87971467575444) (lf 87971467575444)) (node (lf 11953940559313576148996) (lf 12214501430) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 129749620613180) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 9003056034351061729318) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 131948912214080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9298240007368016167084) (lf 111059801817096) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359055) (lf 990907372917162066) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 9003056058540317540434) (lf 155653)) (node (lf 102816082665643) (lf 100066027552796) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322848423038629232654) (lf 117655797940288) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 7379508371979579588652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762089264516544363790356) (lf 963883575726997582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138554908754148) (lf 115454627168268) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537312389) (lf 13087752250) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 900815587818078254) (lf 67624059232299) (lf 67624059232299)) (node (lf 105181121531399715726983196) (lf 945837291984273428) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609606975708) (lf 11946098738) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120957017759892) (lf 85771570872336) (lf 120957017759892) (lf 120957017759892)) (node (lf 109964384813188) (lf 100063611879478) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 101160975827000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 10469507100) (lf 59926403964941) (lf 59926403964941)) (node (lf 16175079625) (lf 927851480038883400) (lf 16175079625) (lf 16175079625)) (node (lf 16040714415) (lf 8707745983091911983112) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 810737553593761820) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950966136882) (lf 837764094328520748) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 1135030259721961556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 81369766526996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642899) (lf 10939727936) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 8264979113515059462196) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 14966734898) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 13288128572) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 102264245534736) (lf 1269903) (lf 1269903)) (node (lf 127007083520135) (lf 900822188109135930) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 945866978798223434) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 990893079266000952) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 10469670940) (lf 16040452263) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 8855446071655795523656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 1098953083654438920) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 837764099630121004) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 900814489111822380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987481672) (lf 9127583752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 8389615675) (lf 1044916484390453268) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165808386184) (lf 688163) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723570745373) (lf 12080283700) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 14094426194) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 127556637229126) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 1135009369000935482) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 120952655151192) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 120952453791804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 8265123215508996046876) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 983124) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 14764703756) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 900827139937992756) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8265069181109560524844) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 122607894986764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 134151559610406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 8264979114614571089974) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 16375513183) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 134155183489116) (lf 3219847) (lf 3219847))) (node (node (lf 819750800901554310) (lf 774704905868115996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 688192) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 7748299118475156291592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 1062957271447437380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 1099005860212703320) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 819740902141902876) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 1135030259721961536) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820593553129611) (lf 3359103) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8929061901273685835922) (lf 8264952087519248678956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587159) (lf 9298122896727891165262) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980596) (lf 97866467393556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 109964249595968) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 7600959373956556062766) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 990873288258060308) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 134152364916786) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 6715389541134645952528) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 900822184887844922) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1098979471933276216) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3178845) (lf 1089541) (lf 1089541)) (node (lf 15839109290) (lf 1008892084880932892) (lf 15839109290) (lf 15839109290)) (node (lf 131956429406408) (lf 981894675970031688) (lf 131956429406408) (lf 131956429406408)) (node (lf 13577380161132323242088) (lf 891787498916200456) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 900827138327379996) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136852) (lf 837764096744439852) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332287348809) (lf 1008923972329013334) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621024345) (lf 882786896731209748) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10134659209) (lf 109962102210632) (lf 10134659209) (lf 10134659209)) (node (lf 33539064438813) (lf 12080119860) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1564732) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 14764703804) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1008885487811166224) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 117660227125306) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161865) (lf 1004423676739420234) (lf 7584161865) (lf 7584161865)) (node (lf 3162411) (lf 9003056044246666379320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 131951865233436) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 1135017065582624840) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105585) (lf 9003056017858387312648) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 11543085091) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 900814491527741484) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 909801897895477256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 9003056024455457079316) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 14362894422) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 12080578612) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 778328) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 13556711498) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 1008885487811330064) (lf 319523) (lf 319523)) (node (lf 12101532526851584983048) (lf 1080966173204283450) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16846266603) (lf 134153237332056) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 1098999263142838332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3309941) (lf 9731907719) (lf 9731907719)) (node (lf 63225610002451) (lf 1008892086491807772) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135158293) (lf 131955757547606) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 91263491948556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1080958476085788716) (lf 4362543159) (lf 4362543159)) (node (lf 53332555817045) (lf 14965997580) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 108863060230186) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 123156241842260) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1008906378532094006) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1004410480989077554) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 765703200144965670) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 8264925057125391384604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 16107044928) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 91268592222216) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424585) (lf 9003056050843736145988) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 102265050841116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714383) (lf 113263120072776) (lf 16040714383) (lf 16040714383)) (node (lf 16175194347) (lf 891787497708158984) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864371) (lf 7379517379178834346028) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 1008923970718318676) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 115458653700116) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659591) (lf 1597504) (lf 5838659591) (lf 5838659591)) (node (lf 855786745484361882) (lf 138550143057966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1135030266232520860) (lf 1099000914557960212) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 111063023042616) (lf 1007735) (lf 1007735))) (node (node (lf 778255) (lf 774698308798349328) (lf 778255) (lf 778255)) (node (lf 98530627489893313900199942) (lf 981886979388473402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 8117450199120411656248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 109961632350236) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080987069697294480) (lf 1135017065582329928) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200706664) (lf 8560199052099731406856) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 107212853379100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 94563637657644) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 9298167939321234718810) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 7748524305053594992660) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416458901) (lf 1008916274136809539) (lf 12416458901) (lf 12416458901)) (node (lf 35738221977629) (lf 1135006070465888308) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 13154115652) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056383) (lf 108864805060676) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 900799095949033488) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 12483231802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 115461539430482) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440943) (lf 990899676335603772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 16174669969) (lf 9298086840443081441308) (lf 16174669969) (lf 16174669969)) (node (lf 1089988771729391762) (lf 123159127523406) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 11140382732) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 927836092177694764) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139083) (lf 1044940126038065160) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 11140562982) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 15033720928) (lf 14698127515) (lf 14698127515)) (node (lf 70922862567457) (lf 963869282075836468) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876131) (lf 14967079004) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 127557442535506) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400995) (lf 6862963500321660567580) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 109956800512064) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1099000919389798492) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 3408249) (lf 13490069641) (lf 13490069641)) (node (lf 92487031319406406267060242) (lf 1134992876326813724) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327403610181) (lf 14630715482) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 1062950674377408524) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046450943836164) (lf 12215148598) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 963864886311043116) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 1004396185324437524) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 127554758180906) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 117660831383638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 900819986669961270) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852630117) (lf 111057050353724) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 990883183661121574) (lf 3326217) (lf 3326217))) (node (node (lf 7046897673) (lf 7379508363183486566428) (lf 7046897673) (lf 7046897673)) (node (lf 120410416439435) (lf 1135020364117164096) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091565) (lf 9127297032) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 1044943972181147718) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181585) (lf 123158724870216) (lf 13893181585) (lf 13893181585)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 89619861864464) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 819749698234925100) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 1008926169741606996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 134150351650836) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 123156241842240) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 837768491032854580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 974943) (lf 127555697705016) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 9297969740255699828752) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 1135009369000771642) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 945857082723811384) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 8855337961075482624028) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 963880279473832008) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974511) (lf 8560235080896750436360) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 89620667629596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 94566053576748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691792317210438565960) (lf 1135039055815180400) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056315) (lf 8117513229723985657876) (lf 2056315) (lf 2056315))) (node (node (lf 87970997764232) (lf 13825064995) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723839311901) (lf 8265042163909842763828) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 14966898758) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 127556503011396) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 113259361976336) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 963872580610719802) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 1044950569250971730) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277107) (lf 1044943972181000252) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 131953073684624) (lf 85769960718364) (lf 131953073684624) (lf 131953073684624)) (node (lf 48933972369477) (lf 14362001492) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 13153894412) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 13087653934) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 11543707692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1564684) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 11140792358) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 16107724912) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 1135006070466052148) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 15839256684) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 15838576728) (lf 17248952545) (lf 17248952545))) (node (node (lf 6912663591) (lf 774704903452196892) (lf 6912663591) (lf 6912663591)) (node (lf 15638012101) (lf 1080973869248479296) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 74772696367112) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 8707809066472044118084) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 102816485367955) (lf 783720901215895596) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995510293) (lf 138553498501216) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 1044942872669356044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156100) (lf 1135007172595253302) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416630964) (lf 9298167914032467279916) (lf 12416630964) (lf 12416630964)) (node (lf 68725987057693) (lf 891794096455729172) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 11945869362) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 123158389522528) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115941660810297348) (lf 123157516910646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1004411581708681284) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 7453313361573549899818) (lf 3326221) (lf 3326221))) (node (node (lf 32438747504683) (lf 8855247889082935050268) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173196812426) (lf 8053751872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080994218402152620) (lf 115457848393736) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440975) (lf 1044950569250914386) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 9003074072938827055186) (lf 90119)) (node (lf 96218878664843) (lf 819740899725983772) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322920488879339945998) (lf 1008926169741606976) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 134149546344456) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 98967589650476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632852) (lf 1008919572671791182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980596) (lf 990907372917112844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147990677) (lf 1008908582051905594) (lf 12147990677) (lf 12147990677)) (node (lf 67623924949035) (lf 11677466670) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1004418175557320724) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 120958225186866) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270351) (lf 8264843985735028801552) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 963870383869182006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008067021611204) (lf 107758515585092) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 990893079265771576) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 927827290380304412) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101141137) (lf 7896134315027861192776) (lf 15101141137) (lf 15101141137)) (node (lf 8855513644349823500462) (lf 9002893888271801679880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 819744752848519196) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 8043618180232095678508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 131949449314388) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 1098959680723976212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 138549404860480) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504365) (lf 8855274923874838855732) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 12819300408) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 13556596796) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 8264979093723850162192) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 9298059835337991585850) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032807) (lf 1004418179181199434) (lf 8121032807) (lf 8121032807)) (node (lf 3457321) (lf 1044936275599753272) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 16040452239) (lf 117658213859356) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020455122562727954) (lf 1008916275747618888) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974509) (lf 8560280116893024223240) (lf 1974509) (lf 1974509))) (node (node (lf 1187983) (lf 94568939257900) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 7896107278036934131756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 14966390792) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 1098959680724205588) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1335380) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 119858847760436) (lf 532543) (lf 532543)) (node (lf 942183) (lf 14093639762) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 129755660517446) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319057) (lf 9664659472) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 8855446063959214129210) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 122610311200856) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 127550328864828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3539313) (lf 1140924423) (lf 1140924423)) (node (lf 30240126951443) (lf 981870488727535644) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132995624981) (lf 16912449620) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 15570108428) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 927836089292013612) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 6375833612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 101166478721066) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477261) (lf 117653516222499) (lf 33537319477261) (lf 33537319477261)) (node (lf 614467) (lf 900819985864589366) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 16376389748) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 129757942218856) (lf 3227907) (lf 3227907))) (node (node (lf 1035927981531652258) (lf 9297933718055750565916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 14362001472) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630956) (lf 666607517547266056) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227975) (lf 1098986069003272260) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1099008059235991640) (lf 1106053)) (node (lf 129204227498123) (lf 9297978754052024352796) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197967) (lf 131949449314368) (lf 13893197967) (lf 13893197967)) (node (lf 7449960527) (lf 7305739390291907379208) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8265123242996786741326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138554908639412) (lf 101165002326036) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237015) (lf 524323) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 8265042160611307880494) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295962) (lf 1004423673115541524) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056887) (lf 12348522552) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 774698305040252944) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 12482773050) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3277079) (lf 7305793459875714990136) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1080949679992602652) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 1008916274136907848) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657386792662171752) (lf 8117459179931387346952) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 9297996777246626889772) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1080981566367072342) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 8117450179329202356244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416376981) (lf 963880284506996808) (lf 12416376981) (lf 12416376981)) (node (lf 68723570860077) (lf 98961684168756) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 778300) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056439) (lf 15570108476) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 79172890787856) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 119859250413626) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 1044946171204460618) (lf 8121032777) (lf 8121032777)) (node (lf 3309867) (lf 891820483057057852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 10469965852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 13825114190) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 9932275724) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 9298059827641410191404) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 1004413776705437704) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 93469628776486) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 14631067738) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 138550545711156) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1826904) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 134153975529546) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 79172890951696) (lf 352291) (lf 352291)) (node (lf 12101532535098123534344) (lf 9298239979323086733370) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 134155384815704) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1099005860212703292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490004103) (lf 3342709) (lf 13490004103) (lf 13490004103)) (node (lf 63225878437907) (lf 9298167905236374257692) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133264076869) (lf 14362280022) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159669) (lf 91265370996748) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801122323) (lf 1080962877555081268) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524816023607) (lf 94566053740588) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 12819005460) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 115460130095146) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 10939727956) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 1080963973643763766) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 97862910935090) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 801731997163995174) (lf 3326211) (lf 3326211))) (node (node (lf 3825524745) (lf 783712105122873372) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519691862294538) (lf 983104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 93467615510536) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490121) (lf 9003074065242245660740) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810658) (lf 837755298235498524) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 13422461000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 74772696760328) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834773) (lf 100067101294636) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 1080981565829988436) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 9932832788) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 113260637044800) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 8265069182209072152622) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944732) (lf 12819152934) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 115461069619256) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 810727102059282448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 1008908577555349562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8560172056890246201400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 900805693018800156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131956429357200) (lf 8043744296414825070664) (lf 131956429357200) (lf 131956429357200)) (node (lf 132507192107241) (lf 8707773004689676255240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 101167217918100) (lf 981879282807078956) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426865737) (lf 1135026961187274842) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 891794095985967124) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416360585) (lf 1008916280780783688) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311925) (lf 109963242962996) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 14966882372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 115461874925636) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 7896107262643771342864) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 115455096979538) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506479) (lf 1044942872669356092) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 16174653585) (lf 963856087936303132) (lf 16174653585) (lf 16174653585)) (node (lf 1089990970752647314) (lf 131955220676686) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 11408850956) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 1008900885470511148) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 119858310889516) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1044909887320743944) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 107763280150566) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 15033172035) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 981883680853753908) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 15570821224) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 134154512400466) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 774704902110019612) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 963880277192015936) (lf 15638012103) (lf 15638012103)) (node (lf 16846250187) (lf 1062977062656868447) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 8560199085085080240196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619602099) (lf 7379481350381815316524) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 138553095848026) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 1098979471933243404) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156114) (lf 13087719478) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8120639541) (lf 9298140892434703007788) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 122605479100436) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 129753781469226) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 1008926174237950042) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910847266882) (lf 8265042165009354391606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693637) (lf 6376063036) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 8560172046994641551398) (lf 3178765) (lf 3178765))) (node (node (lf 1333122668064718856) (lf 98966515908636) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1053962173398212802) (lf 117653516222528) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104127590573) (lf 107761266884616) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293515) (lf 1062958370959065158) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 837755300651417628) (lf 1417261) (lf 1417261)) (node (lf 16175079631) (lf 131954818023496) (lf 16175079631) (lf 16175079631)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 10939924496) (lf 5301739535) (lf 5301739535)) (node (lf 64325524332597) (lf 837764092986343468) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 119854821228628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 747678907909849108) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 123151745310784) (lf 1499287) (lf 1499287)) (node (lf 35738222026805) (lf 7379535397975390371892) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 11409285162) (lf 778331) (lf 778331)) (node (lf 909407) (lf 129754720993336) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 819734301314039824) (lf 1564833) (lf 1564833)) (node (lf 113812943986823) (lf 109963645616186) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 8117513249515194957880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 900805695434719260) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 9298122893429356281928) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 9002956938666584981512) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 1134996726765027356) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 1135001672419377196) (lf 134152566751380) (lf 134152566751380)) (node (lf 12691900407449987498068) (lf 1826879) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615731) (lf 8560235087493820203028) (lf 8389615731) (lf 8389615731))) (node (node (lf 101165808402580) (lf 13825761358) (lf 101165808402580) (lf 101165808402580)) (node (lf 33538661785629) (lf 8855337974269622157364) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 13557555274) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 129755526299716) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 9664364560) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 1008908577555513402) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582792) (lf 1062964968028889170) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424565) (lf 115454627168316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 13355901063) (lf 13355901063)) (node (lf 16107552912) (lf 1134992876326518812) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610195) (lf 14630469716) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 13288128524) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 778252) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 1335416) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 8265105214304626065460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 15838576735) (lf 1990891) (lf 1990891)) (node (lf 141304157569248) (lf 16375513176) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 109959216431168) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1044909887320064008) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 9002956971651933814852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 6715425585324827770924) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045589) (lf 16107110512) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676543674628493180980) (lf 1062957271447273484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537312403) (lf 102265520652346) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1080958476622889004) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 107764085456946) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084564) (lf 6641530507245635469328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565910645915652) (lf 12214796342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 909834883244310596) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 909820588183748650) (lf 3375377) (lf 3375377))) (node (node (lf 90067113590792198824411146) (lf 9297969746852769595420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 138546787287104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399415980) (lf 9127526408) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457359) (lf 1062964968028831826) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 1044956066809086040) (lf 155655)) (node (lf 129204361732267) (lf 8043600157037493141532) (lf 129204361732267) (lf 129204361732267)) (node (lf 12322920488879339913230) (lf 1080987063388209216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 8707628889501600137224) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 810742496564248620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 113257751412814) (lf 1761367) (lf 1761367)) (node (lf 138554908754100) (lf 120952453791756) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12147925125) (lf 1080966176089964602) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550665754) (lf 95663149285422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 81370236518420) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054703836) (lf 127555295051826) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 516129) (lf 8855139796094808195088) (lf 516129) (lf 516129)) (node (lf 1026930679425286276) (lf 1008906380142968886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 122608700555332) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1044936275599523896) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 1351112876580225036) (lf 85767544635420) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16174882961) (lf 8265069196502723313736) (lf 16174882961) (lf 16174882961)) (node (lf 1974385) (lf 7453376393276635529224) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 13892722831) (lf 13892722831)) (node (lf 11363716797751741530132) (lf 8264979109117012951084) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106603593) (lf 138546787582036) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077753) (lf 7305793440084505690132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 13423108168) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 9297996781644673400884) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 12348809272) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 14093533244) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 9664200720) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 113262180548666) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 111057050468426) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506473) (lf 1098979471933505592) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 119857237147676) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 9298167929425630068808) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248952553) (lf 9003001974662858768392) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 900814494413422636) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 8265042159511796252716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1004410478170505224) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 8560280123490093989908) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1597524) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 123157382692916) (lf 516155) (lf 516155)) (node (lf 942187) (lf 14966997074) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 134153707094086) (lf 8658067553) (lf 8658067553))) (node (node (lf 1843361) (lf 138548129792016) (lf 1843361) (lf 1843361)) (node (lf 57729259970569) (lf 1008908579166224442) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 127550328922200) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 134148203937852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899086345) (lf 3195253) (lf 4899086345) (lf 4899086345)) (node (lf 32439284424723) (lf 9298140883638609985564) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 119861129461846) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 15838576652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 963864884029325356) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 122608834625548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 11408998442) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 117658683621460) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 12214337590) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 91265841168422) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 134155988795496) (lf 3260675) (lf 3260675))) (node (node (lf 1035923583015338118) (lf 783712101364776988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694914) (lf 14630469696) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 8117233999950018412552) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260743) (lf 8560280149878373056580) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 9003056064037875679324) (lf 1138821)) (node (lf 102816082649227) (lf 837755296893321244) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 1135039055815114816) (lf 16040714439) (lf 16040714439)) (node (lf 7449927727) (lf 8117396129536604045320) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740152582149) (lf 3408255) (lf 24740152582149) (lf 24740152582149)) (node (lf 33538930286643) (lf 6863008545114027376684) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9298239990318203011150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 9932603412) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 1335360) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 11677630510) (lf 138001260109979) (lf 138001260109979)) (node (lf 123160135155868) (lf 1044916484390510612) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056879) (lf 107764488110136) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 94567664025616) (lf 778267) (lf 778267)) (node (lf 47834057990151) (lf 927843783054721082) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1062957271447494724) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 85769960554524) (lf 25841409253391) (lf 25841409253391)) (node (lf 131955221397648) (lf 1080973869248577608) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723052) (lf 8560181037701221892104) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025331) (lf 900814488306450476) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882121) (lf 1135024762164019286) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 8560172037099036901396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416376969) (lf 981894683016511560) (lf 12416376969) (lf 12416376969)) (node (lf 68723570860061) (lf 1008905279020466228) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 1826876) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056431) (lf 15838576700) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1134986279256588304) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 123157785346106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 1062960569982378058) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391789) (lf 945863679390810172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 11745468561) (lf 138548935098396) (lf 11745468561) (lf 11745468561)) (node (lf 1089990970954113218) (lf 117661569302606) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 81369766199308) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 11543273516) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 113261241024556) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 945830694914506760) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 97867675353126) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 14631329882) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 927840484922605620) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 14765514844) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 14093582418) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 12101532535098123517960) (lf 1135009369001230394) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 1044956066809110620) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 891820484265033796) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (node (lf 92487031301390908245950482) (lf 1080949680529866780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672078421) (lf 138552827412566) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 101160975794188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 837769597188259894) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 1135001672419541036) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 9932890132) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 11409227818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 1008923975214694486) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 100063611715638) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 122607492595762) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 882796790993616934) (lf 3211529) (lf 3211529))) (node (node (lf 7046897703) (lf 6862999529118679597084) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 16912449600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 97865662087176) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 945864779305205830) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 7896044218846057807900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101190345) (lf 117661166649416) (lf 15101190345) (lf 15101190345)) (node (lf 16175194319) (lf 990866690986704904) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325524299827) (lf 819749695819005996) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164759) (lf 117655797940308) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 120956211920916) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 117658683621440) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372998078618) (lf 819754092523339828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295900) (lf 11140849702) (lf 138553499295900) (lf 138553499295900)) (node (lf 1007711) (lf 12348751928) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 98965710602256) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 1080966172667019322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 9002893914660080746552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 7896107269240841109532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 945830694444744712) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152768102578) (lf 1008900880973955116) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526963769417) (lf 1080987063925211232) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 8560181044298291658772) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416458889) (lf 109964249989192) (lf 12416458889) (lf 12416458889)) (node (lf 35738221912093) (lf 900818887158333492) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450662432) (lf 13289119814) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023647) (lf 13154058308) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 8265042144118633463824) (lf 6509830173) (lf 6509830173)) (node (lf 48933166964805) (lf 927843783457488954) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582820) (lf 122609640079442) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 1098986069003108412) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 11678351504) (lf 981870486714220572) (lf 11678351504) (lf 11678351504)) (node (lf 8929206034056095482002) (lf 13825409102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 12348489740) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 1135001675037114412) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139035) (lf 1062924286098661384) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 111061815083046) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 15033983072) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 1008905279020630068) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 15570108511) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 14764703832) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 981894675969933376) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 9126903816) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 945863679793578052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 100617462112403) (lf 783720898799976492) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 131956428636256) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 891820483057057804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 981884785264377910) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120705081) (lf 8855446056262632734764) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 882786897200971796) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 134151828045866) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682645) (lf 1080987066810892384) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953868501719538221060) (lf 900819989085880374) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852564549) (lf 120952655151164) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 9002893904764476096550) (lf 3244301) (lf 3244301))) (node (node (lf 162734700691464) (lf 810733700471226396) (lf 162734700691464) (lf 162734700691464)) (node (lf 981897982089117834) (lf 123151745450048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 108860778528776) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342667) (lf 8560280150977884684358) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3342681) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 9297996768450533867548) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101190289) (lf 13422755912) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 882780299661443080) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 13087408144) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 7379535393577343860780) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 1080987063388209236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 882786895388966932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 131952334995520) (lf 1761431) (lf 1761431)) (node (lf 35738222026797) (lf 102266661453876) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 14966669354) (lf 778327) (lf 778327)) (node (lf 909375) (lf 134152767569976) (lf 909375) (lf 909375))) (node (node (lf 1826977) (lf 8264961079325340647440) (lf 1826977) (lf 1826977)) (node (lf 127008023060679) (lf 900822185693216826) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 8560235107285029503032) (lf 3162407) (lf 3162407)))) (node (node (node (lf 107762072748165) (lf 3539297) (lf 107762072748165) (lf 107762072748165)) (node (lf 16040452267) (lf 9298059818845317169180) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222141603906) (lf 8265123239698251857992) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 1044909887320686600) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 810742501865848876) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 134152768102548) (lf 109962706092076) (lf 134152768102548) (lf 134152768102548)) (node (lf 12691900403601495457864) (lf 1004384089891045384) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8389615723) (lf 9002956945263654748180) (lf 8389615723) (lf 8389615723))) (node (node (lf 101165137297544) (lf 13825065027) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570810925) (lf 9298059832039456702516) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 13556768842) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 134153572876356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319069) (lf 117657408552976) (lf 1319069) (lf 1319069)) (node (lf 48933166964745) (lf 1080966172667183162) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033566408) (lf 1098993770618060882) (lf 131957033566408) (lf 131957033566408)) (node (lf 3359031) (lf 990907372917112892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 16107536528) (lf 8265105201110486532124) (lf 16107536528) (lf 16107536528)) (node (lf 48933972369429) (lf 15033172052) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 14093533196) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 837768497676632116) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 927836086876094508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 1826828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 127554489745446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 1597560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 9298167918430513791028) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 15839518828) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 127558113624156) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 8264916049926136627228) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012041) (lf 1135017065582231616) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930661) (lf 81372987424776) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 990899676335767620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 6862999537914772619308) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 138554572243056) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 108857557303308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925139) (lf 900827140340645946) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 1135001672419835948) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 909808494965243924) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 108863597101106) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759898) (lf 6862891436130552741904) (lf 120957017759898) (lf 120957017759898)) (node (lf 125907571875973) (lf 138550679928886) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 1004413780731969604) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 1044932977064869938) (lf 3408145) (lf 3408145))) (node (node (lf 90068884478223274941366282) (lf 819740898383806492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1008923970718318656) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598572) (lf 120955406614536) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490127) (lf 1098993765584666706) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p30697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca8a2c1d50d9a1b1c14540ad815a02a4014437b86c20dea8a1c559003a425a8a0c51b0eaa14ca80fc159203d3ae675c845d08ee11cc754513f864244fa75cceb908d6119c7554eb99d7211fc7eb445386de114a89fc4f9221944f608f9114a27706d4190814702e144e62358fd8a26f056c05081b0a26b15e42dd47958fa61e520b7c171044a05ba886c1bd221944ce0a586c5087213227a8c6cd06293ce67a88f351d22119479c4e9d896612a45ff45378a3614da1c3c03b070d39b674e8f7102ce39b26f2ce151bb6059c6f251319fc23b0c23d9006a25f18543098568a25b0d3c08e82d8a25706dc27c851b0e9a42f4894c6af224f20dc43ac87710e9449628d81b709f214ca891c5950b6d44867588fe508be3f7288fcec91fd211a4800511d8e4a1cb437f511b86c200dc07b8e3906f5114e332845295572aac5178a1d063e278a88cc14f02f1445e3ab85f30e014456293869d073e1282889c1c70279114e0748452a2232934887c4f918f1443628d87550a6642241ad50ed86da17642b44aaba1da2aec1908aaaa217156400e81e8a213148c0e387590a790c5e1a68316a20f065c0d08138a20b071c29e5103837e06840be510181be115287fd0f321ed43f687e846108b23cda87ecf4f08da3cd287dc28b0052083c87cc159063143de02981e8a1eb1494293844ea1e716742cc873ea1e3080c18a426f839e09ba877c1bf027143b6195833717312f0652d8bc106422fea875c36f01be114a874c6cd062d3d467a88e9308c23a5a7a8c47b08d23d425d9cbed149a0c845d9507f8eae41fa873c36f08a5439608e82dea08f07442ca81e48f63411c3d850e3813608e218cc34d063143861a686cd0631437e0a8817ea1bb17640448218a1b71d0c33886e883fb073403d81fca1b3188430e8568a1af122425f437786c20dda86ac3e1081e0eca7f9c9b11466024455f4fcf9fe63f841e08fcea18f088c8634ff3878e0eec7f950d38e8a1ba2868c11f093d40f61b285c7207a0802867c035219143360cb81a10275432e1a686570cb60c52100c1cd00fe0802864c57506f9431e2ba85c506c2073403d803504021eac1be47dd90621f72862c197034205023c4c8310f11430e32386390e7d391e0ea811b01c207a42ab82869c731f7c3c5c7c50f1520ee41d847d08ca38f241dce3908d6391a36cc5550aae1b6215cc755064206d40a58347106620d441d888d110a20f43e187910f9e420c0b8901104c203ac17182b896df167c5b750c181de05c285fc5790b2a426285ec4b30a65216e441888510b542ee3a48358a173146c3a88534a16f15cc36f85eaa16b0dac2948527076542ce126808301620fe2858c07f03fd1ee643f87b8a15f2b5c2f08c7a82873c3c0f68ed4827f04fc0cc8142a15b03a422b42c586920b12855c03106f201a43b7c76f0fad42161a29084a15300c41bc50a786d6016405883b283cf074402f824303cd42961648b6ea1471f1c850c88d0f61427e4428790a13b047c0a0509ba08e1fe284cc6c90d8e15a284bc1d103cd2dbe0e88b6ea12b15ec2db5093831a02fa848c60b0c61423e30581d9047142362848706a117146c0de90850a6a42263e79087907a20ea842c1bd06b9420e362814b060d42061a686d520ff184c39f507d8a4a0d3436b873e870b00f41c2507b8cca03a414341838caa1a220c0c181032e060a837c54920de17aa83cc58d009a0e5a83bc1c502811dbe440876ea0eb1b3439f50738dba17aa838c7610fa941be426887f108141b62e185e6a0d706fc09e506986f217ac833c7d9109f21bc42750618dbe19f23d5d0610f554196350812905b9418e06380748fdf1fbc830c87f0fa9417e00b800f00e94176098812b0361416e33186d7051103e623580d101f141663508129093d415e3f7887f0ee9415636584e2a0a30db482845ed8b2a0b3c02d81e88bd317b42a085e8a0a704cc09681b0a0a3176404483f8a09f1b5418a504d8ad2189432b873e81b3036c06c81b08e1314a4311841487070da41c147078e0e1c8c384502983aa0ac4814504b823a0be409c47e990621fa2824c7210c62222c823c88d10b11f8643f87ee8ec31d843f0504590fe1eaa424c01f02150e262c08388900f047c0d847698ed2201a1cac58907291d8e3b188488f771da43dd47e38ec61f8a821c7f110de2012820c369070d40fe1b48388a07b0fac81dc76b0f5940e62f590378fde21fc426503586d2160c1c450338c9216e23fac0dd02151dae3b587f48f3f21fc3cf503190721e0e43087828c03048c09380288bfb18042a685fc824b04940908028a05f046c08c8028a05b1b2c0a984e29727026c0604b6f80be07a21adc34506b51a36040823d04351a1e346854f0d0d2ad617882f505ce2dba552cab506620c745528aa709d62a8a55ad02d17260c9455a84eb156d2e4e5ca84eb172540b655989cd864a2e424e4c9cd139612b44e4502ba05611642368f8ea0573e442308f9aa053037432d8286a04f06640d0817ea04b06fc08e8140a047053c0a983faa0431cac394817502ee06c280dc19b034605fa80cc3b9078e0f0c7154293a032406c1498f30a03f1cac39182090631406680c829d051e3c2a80ec43912950a4e1498efaa0373c3480ccf1f052e3be280bc05700b606c280ac45b08da3aea809c36108ea0dda808c1bd06b1) (ReplayFast.packedGroup 6 0x1a5619d8694900f149c40346eb8e920d6c37591a790ae1f228d2c10301fa00a28d1c815092143ee0de90faa2d745ac31751a1a06214da8cfd0a10ef9467610385daa157049416f4835813e101a34ac1b509f643ea307c6d709cd0c2628b84e484df1b0c0a3834709f61d1c0db851b106620d43e1909f10ae0c24183817102e61bac37490ab00f6171432880cf0bce213482287b90f3a07fc13786950c1e21028cdc11d05b946661ad9179017d465e8b6862e8f1f20843c747958f2a22228cac0672175132e0a584caa327066c0d4813aa323014c84b518f8b020e028c6d17906b5462e3a4835aa313054c272518780ce03028c2c59f0761460e36084ca903f1e2c40f5181a14208da8bfc15d0dae1392319c735094118b6319870f0c5945f60da917b8ea60d6a8bcc7850f9d45de3aa835aa1f71d5487d5175827e047417d51738af616ea8b8c85f0c6145be36584e4a2db1f44432516ba2ae14da8b4c38d0799459e0288074a2cb052436084390991458e3048630a2bb0e5c8abd08710c5453e3088238a26f1ea4432478781821e1c31851338ed21f6a895c1a90281448642b8834a1ff451c81880c0a1f70d6c3e79087072d01460278051036143c62c990e58af216da849d09302e5438e0ca8844a19302fc31787878f0e21923eec5770fb942fe2bc9122a17b0e6c25050bb813a0302859c0e90cca0a22858c00d0032042a855c6e90ae61baa854c1d521f50ae627782b8a0d30d84834508b83a2457283fc34f21c941ce0e890fea07b0d84855501386da42ca808c1d1229d391e259912a97273ae489048978e9a42f244ac57320e5224e1a2908a91230d348ab488f8a4a44da446c51d22652216364907e910701fc81e48818696438a43fc35121e121de08e8e4690df074485f4861868a42ea41ec361219120c61b090a8872b171c858436386c60e521aec34506b908de1a5823683ff07340ff43ef86ca0fba29ac1b917250e5e28d853487230d8c1c842c786c60e5a0eec349058d072e0e581dc84730d2c11c4235869608d21f5c36507d50b0e1a482c284e7073c1394271839e09c2414c34520210d661a2835886af0d141ab4355868a0d521bcc36106f11f4e01b901286eb0d841ba437d86c20df2221c36708850e4e1b1839287330d8c1cc443f86ce10fa223c367088d11061b384408997147426544058a4210123e8c7d30fa11ede3e987b68f531f4c3d447878fa61e1a0cac83d03291e4e41e87928fff20f43ff47ed907a20a23c2c83d0f091f1641e87ec80171f14005477b8f8a1dea3b9c7c50ee51de64188778901320c4404485f90c2217a3fec8610ff91e9643087a4901b21dc40647bd90ee1ef240ac87710291fae43b87ea90af22144414823910a208a3d7c8850f5d210644688408edb22343b64821911a2082408c88d10211fe644687f88f8722343e147bf911a1efa08bc857022d21a642b8868905f215c417481d90ae2072416c86f10591fc643787f08eef21bc3bb481b9102206a3cec87f0f391d7e43f875e900321fc400472191261c82445c8970e41211e4478720908b2254390484391221c82420c88b0e41152642185488f3b21042a4479b908e15223ccc8450a9106563ce81948f2f1e6c0ca478d8f3206523b6c7970329045e3c6811680171db400547678ece002a3b2c76500151d7e3af800a8f2306dc28d8535106a22143c8814702e2220c36186e9106622343e18299060d458601e903e860f0d1c1834309868e0c22264c51d0991123628f848c891f147c24744918a3e1242201c5210805101e290840687d30d941f443ed86ca0fb21f3c36507cd11161b384448a67146c29945318a3614c280ac475202945460e9915087130da41c4514b8a4a452a8a0c1bd22813d461a68f50870f0da41c350558a4a4152882c523220943de0e890f6a1a3149c86850ed83a643b2874c34d21d144061b79100a14b167c8525147837642e2842c755210908062e38200a15b1994856505b83aa416a841c347210541e61b19078870b0da41c2504f869a413a816c509205909361a8824c882b14a420a421383a6084a10bc1d3042d08560e9821489bf149426f438186d20e021fec36d07f90fde1b683f687eb0db41fa42db869e0b6a16fc34f05bd0b861a782e0889f0dbc227431b869a0c6a18ac34d06290c4e1a6831283d307440f441e583a207920f5c1d103d508660e982188d1b074c346428383aa0a0a143c1d5050d115e1b7845688a30dbc22841e383a2078a1d8c36b0761128e29384a28943149c250449f8a4e127a16cc34f05b10b761a782dc85170754145428583aa0a12144c1d50511086e0e9821a87670dac1d943af86d60eba1d5c36b07550eb61b583ac87f30db41fc43fb86da0fea22ac36f08a9126e293849a893b149c24e453d8a4614f2273c52509cd138e29284e289c3149427044e58a4a1392811c36d2045442e1b59146a1eb0dbc87a50dd83a643722b3c567221541662939058a0f7075483d5065869e41922f6c1d10bd9457e01e9034a2bb2dbc0f4859507c1079e2cf81e6a2b700dc1bd4e399c720dea8acc5570d091e8e43b87a2902f20f440b47c190ee1f028abc203062545560a881788fbb19ec1bd87dd10d5454e067911aa2a308f40408216a29f015c0569096a29b071c0a0514b82b641528a4c05300be0f828a3c05f0b3e)) (q (ReplayFast.packedGroup 6 0x3de07b8e671cd221b27a3c2c903d121b64368dcb1cb139a607b80d1255503de1508e58801739a47b48e050a9e152c0158011001a03441b38c1512860f047a383af076210241ff84871e9a01f42e183eb0fee1fcc3c5800b0ed201142218ee301ee194c785828d050e0b2478f829b1e614a9e2a7854b005600440068e99254e3d62405c80b25571e2c07b52a7886e4a9c1d8848720b23d9c068864f0886202c3c580f7051a0a641438f06a54f3d0c95392a9877e3802953c489086e30a4952c11f09394a8e396872525431a04380529f810e022418c52258d42489294ec54d0a9610241d7929b802e0fe281cc07d0b8640e41f552998412056418952118562484294bc659252b133488052938eaa0e5a0b9c1b502e5111606b865308894a4637e920aa51f1b6c2f5528d86462a02945c7d110f94a263a7835ca50f0cec556527d8a9a15743414b6194062d9c1908b60a4f30cbc5c8523d8aae153c2dd506186fa419c2f34dcb88d6193c8304dbf84aa16e26d9cdbf08e6119c6d94dbf9b7e116c6e5515386a2097244ac5c51129358626383ec9a2b196487340cb9a2a49e40654d4f8aba086a3d5c7ab06f1032e93e80cb1a6f35542b88d30819749f40658d149a431f043c64ced8aaa17da1b1c2bf06c60ada345c57f0d0615742fb4363869a0d3c0e7c0dd0515033e91e87b11101032e69883631aaa49ec69b83b90d1633b40678d4f08f6032a067c1cf069e0d446908d610afe033a690c68b19da34c41b18d5524f634dc1dc847f01970d3c1a881e50aae032a345c68b1aaa454c93d8d371a6235541dc9241056635846a483e108e61a946184d1b85d62e0a067c6fd1a361a0a065c34d069e446c06580cf05163482942c1610a2d454e692924103e63302345c1cf06c6454c69881ab033a4904345813aa2a735546b08b4b0d4a35226a1c47f22a51a162ae868486c70a341b18d21250a20c4692468b8afe49ec69b92411982011c0188d55077216240d587390942352434586fd1a9e11b41bd87d50ec20b1c24491cd1a854a161478d2a8d170d3c1a88d1b0d1520c61a782fa839f0d341a78351039e348441880190516346e2ab81e490630d3c1a881e286c70d341a78351050a0a0c2ab826d803207aa0e7c1cf1aa909ae03d8094839f073c9208cc0839f49ec1a6834f06a2078c0f28d311a6e356c02080170aaa161c01883c70436346c0e78d3d07f20ffc1b187610faa20c20e7c5c506c2073c1a6834f00fe0de43ea879d0ebe09b41358b60a5071764044821aa4fb34541a7835124fa152c0f25281802240fa93fc55507f149f693e8d148a8b0b1c2a28442a4fb0d3c1a8903f001a078a93dc34f06a2167c02f81eaa4f30d3c1a89046a4ef475c0b85275820a143a939c489192d49c62c48390a4df0f0c1bc526d80aa0ec2935c07f0b8e0fb2934c07d012d499e190833b1785499635284770cf5498e1ed8380a4c31964341525f8afa0e0292ec0e90cca0a2a92dc5cd0bed222e3db888aa4b30c84593525780f6025a92ac9f113de0c8c4fe52538782162402382c6a4a3160c1c3524f8ca6035c221524d8f1203da925c03b207d49262be9160a48f192412e52458cb24402921c1ab033a04ea920c34f06a248fe02981e2a47b182c3174861866a218291dc3470d8621028ccc1b9233148e63e8888aa46f113425151bf8cc646fa91ac1c7023e14f439284a0a4671a4425786aea383027c8e05231823e04ea3b7c76f06ed48be0ae86d709c544863a39120a45b0284051802880df053c0a6806f00d600a28bcd17906b948ae34f82e0a453070c29e51d583764752913c1bb0a6d077634b811503b942be092802904ee0b7257ad0af18ed27764ee8af509de27924eec4ed09f627728b1c5a922c5489609484a2a4471a443595221829a05e290fc0e701c606c290ec3dd23d5486e1ef85bca1a71b0427890d2a4330d340a881b0a42f054418c51fb822a47ea90ac28d24060a4a8bbc1bd22ed132e36284caa427054487452118cb61a228e5c50b0386437a860c14909e643022dfc841239516f62de854b0b7d424e0d987850f26424a907c15123a548361018318a40f481c0ab8282a41715fc34252098e5e138a903d07b240e0a128d4c1b72351416e144905b0cca138a903c66309c54816396905b05b91ff63fe8838a40703741415201825212828ffc11f0941448629991210dd147f61b7836d09c147ee34b82c4a3f31d140d985e12193024486451a3a3461fea8fbc15703611e4627d8790a3eb047c85e51f384c20b723ccc1490991101620384050b121e641f651f187160f328f7c77b0fbd1b5636a820b0631014601c8051005147b67e38ea308fe3ec28f5c03b070547a62cd83b0a3cf047409e51e582a6141c0bf51e382ba0c5a8f0c54d0aba1a228efc57b0d11477642f862ca3b706fc0bf51d9a2f242120b9c35b02e6475e3c987cea3ab027405f465f8cbe1a8a8e9c20321c14746305908f0f6218ba8e7c14d029e00a28e6c65921d5472e42c862ea39316ac0338786a38f054487051c58e4a1cb438251c38d321cfa8e0c611080946fe32f873ea37b184411b51bba04610528dcc7cf210e14da3ccc76b0f3146de01a8096a36b175c10d51b38daa0c628d8c6cb0a0a1c128c5c33b231546be3f583cc84df0cbc13751ad813602fa8d5c735049946a627d8747072d) (ReplayFast.packedGroup 6 0x32fe65f8dd308d636e265fc47d08ca370264ec5270a5232fa398c5a3193a1cc2666c2c905f53276222885381d64b2a222cd3b07ae11123cec01903d11cc61b285270a523382394c5270a5233322f5c761249911162938529256910f61b28cde87fb0ef41dc8d86871f33641b2c36525720d946ac8d5f088a17ac1fe8cf30ada4b3c67c8035071e10f41bc45eb9ab2357c222836507fa33cc68685eb259e33e22f5c5c5044615b401a838f19ea41a2222cd5f06ca0ff46ac8d1f0e62354c22292cf1a6911162e2822300f615b41b080350e52359495f8d4708c2433c86387d50fbe1f6417e88010ef6213c97180970bd6348c27a84448e630ff468f85c5044615b49678d35006a35341e190690db64b4221ec5c5044601ec01a843c8e530d8423c889520ce433a33cc16102150e3e1c783b919f914461be91ef012d10f629185250a210d961b285250a4610f433c8d5f1a821ca403e85c31ab215b439886db0bd6214c3bc809702c2143a398d2d106c914463ef87d90ef6213c04b85eb02c21442394c02d006a34d490e8cc48cf310f46af82251a5d10f621e836525ae1e7464e8da5257e351c6ac92d71b2a34bc96c87311aca1f6c233864f10d21ca433d833f0cf1369696b8d349b2b15c469a4c9d806a34d23cec365087a356496c92d7257e1e741148c9c9b17173c10c47318e6235626bfc0c708591e7629385291a6a35946a38d411a3e0d842b880350c9e119c1be81cd0b8e1f543ce8ccd8b16162465fcd19221634ea64ecd351aca351c2338ad08e6349bc3984943837a1d541ae908922811cc66c38dcd1b6e119c1be4587a3de0de221ed2bb06c90e3e2938529076a0f1c1d68055197d0d960cf81a706ca0e3c686817b1a2635642918d090d4a11bc4a18ca109de296a21dca3d09de31121c7c365071e10ec6668587257e149421e8731098e116464e47319b8211bc631443d8a4a37346db84630879161e1c783650876333495f85230a4e14943988dcd1b8211642c347319ab21cc43528db708c63c22666cd591b6233343528da8999b36c495f8da508c635646d492bf1b4a35fc61883c9077a333496d8d949aff149c1e892731b29341604e81bb1a034684060443b871e0d946ac843b1afe36446c386a508de250c2638a57a57e360a4a1c525193910ee1b2838f1ab2359421d87298d4a35322c3c4c7193612b4648443b887636c46e6846d257e14946e0843d898e327221dc7310e52148c2928479193a32842768703194d0f9606e8288871f0d9495f8db91ba635646e2845d1b950d9652b915f1a0a34046c580351ab215c495e8db900fa0d9429385250a5236ac62d8c5d189a250c1be843b087a0f943ea875f0f3a01041c785869b574af46dc845b1b89340668287311b5642d49738d00a5cb148c29284f325c94b9e95e846d1b6d4b9627c8c70a16b11847844daba57a1cc4291819f034e14946c184c71e1231c427c817f148d36768ab862e9a0b4af46d28dab1afe1184680c523033e069c2928c5d18be13bc0bf8a4294af4af40cf81a70a4a3434680817b1a0a131c6ce8a5708b234226cecd9d1a1933d63718cf49b3b05b467a45878b0e42d46ce52e38cb603741588288a5c3449c35b52df8fde20f296ec7310e52148c29287010a194b6e293852900aa0f4c1d652d98dfa4b4296bc58122c14b562568c9ca577148c0cf81a70a4a4aea44ac22311294aae95587de87fb149429480890bb20ff2969c65b0511144636d8510a5a3148c292850ca59f149429483f707ea003c2a6903ea59b149c2928ce6a37b027c8de47d790361f5a965c1ad033e04ea964c7530c1206e4963d17106b940f63a8914722ae18c2022c04520794b163a98356a2e345c43e64861837a1d5436084ed066a2184961d1a70dd14b06006854b208133a667492bf8a4e149485652bd8cb243d295dc1790a1d42b606f845099cf0dbc8564ce199ce442c67052b98a4a14a495bc5cd07e94ad602a83aca5672b7456b84ed15a94ac63ac850b24514abe039825ea55b1b5c0ae83188a7f14fc1bd50618aea4182841c31d0532420a8c2c05f23094a9e28d84f70cde225c89386b2a0eb1d5c83a5265a43e439a7a3c5951e8d358603e8d609bbf164c1d740f781ee377a926c007058d3c2621b84e91e11377e01d803d1bbd3c4636584de9e13137c2638c5c9dff173c2fd4e698b9a0fe207bc00b07020f6c07b846b007638046fe8dcb8d4a318a436c6a50b5d21ae10b8555212d0dfe2ec83fa81ef00ec702400b807600f42c1858106fe15f407b800a901708ec84b40f781ee117c1b3c46b1eb9035603e809480f30d9c06a80790ebd202628681530a2d201628685170f13054c27343ff837e05e207bce9b08ba3a52005d2a70016377c60a83c91d29002e2b5802b001a002c07b8e031bae03e46f940f78ad603dc3c4864f01a215ac2a5880b1012152c43588050fe2152c60a83c11dfe0ebc94e83ff1e020fae03e85c307d521ae2218487076221b477f480b8c9e0344784880985322024435880a9013034492647898a9607cc0f887891e3a3d1c770478983e207cc32780d10ad6152c07c878910da3b4c16490971e2208b411d83b1253a3b942438f13039a088c1ca844310121eb23c4c54b03d23b4a07cc2a11b96059c435878901f1202e932880b0c9e0344221848707623d04436c3c11829))) (q (q (ReplayFast.packedGroup 6 0x4e4e7e28fb1078e38529c8c5d304354e2e27784f9185530165fb84f318094dfe2cb83aaa62b072429e4c0f8a964e2a4bdcc0f145a0cbc5cb49718cfe445a49bc31d06660cd450f492d926e25c498a84ad125924de49b897aa62b12dc4b850d5a62a4dfc25784a917a525ce86a859707c124de4b984ab126d25c64b884af12694e3e25b84ad17a94e362bc935ca7171534312538986660cd45394b2586660c7450e49fba71227ec1908b24a7130ccc18e8a1aa6cb15649b2538786660cd4538490b8ba20fe2455c90b11560ccc4715385801a003c0594fcf80b20eba248c691071a3f3c24846b98e9a06dc35c5383810a06c29c0d15726253126393873523fe312429e537f97ba129c5fd531598062f5425a8bf49893165c98a4c39a3fe30e465684ab189130e625b84ad18714df613a90e903420b729bdc3c71bb54de6338866f13ed4dde2768b44a6eb4b6435a53738ba60852333c67f0ccd4dc619990c0a6771ffc3e75315a62a4cea9a3c2f9268d11262248666a6df4ab4287536d8a161c129b5c5570aba18928f1c27d23c5274e4e989d1064229fa4e9c333063a274a9b4d23b0f8d4d9e0ac82168f2b13f43ca53658abe18929b1c1d103aa0b6a893d1270d694d8639787270e01211e4118846a6bf163c2db535d8b1e16d29adc5c90bf5186e30f861a8d7314dc35c8836a6b309f418b53578e8619bc3595355868227529a9d1fb158a2b2c2548ac28d7321d435c866924454d4624f849b024e0eba9a7c36f06d6126a9a6c1d506de19942b4534b84f20b729a4c2ed25d11ae634b81150e5e1cd440a87c10d714d1e13c919aa68b0a847ae534385323c0a9a0c6c50296132299fd33f15f212ac579533f896e12bc57851fba3f612bc2538aeca3f72b9c25a8af2a3473d0c1dd8f3a8e1b02748d146b9891e47ec21b82610ccd1ad635c870d0d694cf634886b6a6774b3c1d583af24620064763817502151d9e0a9817a822f045c3b353398cde1ba299bc1b713014cd627b8adca637128498d849aa667020410b5331989630cc33a8b3ea65f320433a8b4ca65b139c0d084a2a34704548d147958dd21e540b8532b8cee2d2a8d1c38d0d2e468a994c33b13bd0f3e2d683cea64f14248c453258e9a14da991c01f003202ca990c27520c94c7e09482e0a63b045424747479d321d1c7b352db8b4e4b6a3a3c2991e0d14ce3a384f70a65468e8d18406a5df13ec19d92ee8c531d2c314531b8246115275aceab1d6a0ee4761531984ea43a298bc1a105c14c5600683ae89cb139426f815721cd21ce42b8872a6271d442984fcf8322101a70fcfcf1c3d4c461e383c11e654c3e07281b0873316341cc530d82ba055422a530b82520b7a984c4b50cde1ae27fad21f08a938c67fa8e411c620edc7114ff59fea3f4c1df8fe29feb0eec1e28ff4a5431cbc39392a0a60f10dc24247918e8e1e42982c05b03d14c0e7b28e03078e3cf2980d0b305c14bae3a692eaa5ff017c84b52f580b64bd297ed28b0d6d406634991ee9c3f38fc80c8e1ea5f73abc6dc8ecaa5f3047483b52f7a0ce20f297ac2cf03d14bb697a92ed1bea0edc6fb52ed877e0f1479951af837a4bb23fdd1af0ff54bd66fe8f3707763d0296dc74b25b54bce1c68490a5e3037414352efa282422441452ed8eaa46e441452eb896e4b869708536a5d31a4c35b4ddf87b201546ef52e7a24e14da96ec05d21514b6e34986298c521adc96cc87510b92ab696c8335063a2ab296cca9d06522af2968c1c102f14b3e02a83aea503005c10b50698aea41a2937c699250137160dc8dc4a48300d493751ef8e8647ba07cc57301f1033e30580ce8f230ca43c85073a48241ca809c35120254ae623992b8a16b163c85a4dab81ca36aa6cac1b71b29214e2b88852a0eb0d3483a52bb806a0df28d6c1b9235945962799164912f146c44b508f8696423a91bc2232575479634c9236a31706d48c550cf838647921cac1c721390d861b090ce839b07341ca48298eaa20a2816c52520594aee03d85c503fd4ae62bb83c506f54a9e26683faa50315942b1860100520e84250527381b2042a900c6a1240149362c785910e7d47de32d82af0d11202e2ca880aa3df12cc95351a184064ab23fec3970ffa101a8adc15309c543d62ac85510b69431e02e83aca16b17242bc85689e13165c1d74ec78e7a1cd429381270942374e02c81b09b973a5414a8f029b8b0d5485188809b7311e423f8ec69b6343cc80b81e89b57069c0d28da9a37e0a226d2c529014e06c26cac4ef0a6533862568ce09a830c7419089f89a3f1764044850907f5186e30d856891271d544494d0d813a18242034cfd810e13541fd4cf58a4a47da679c6092079336622f847708ea33646c84ce18e9a488a65fc4510a9e4a024d4c2991a45214e1dc915a8097012c398c58322be06b40cf924b0275012e2d1843d00963532355c5230a5235fa025c85300c634d465f873107fa15c401b837b0fb620743ef878b0faa1d84063804b09120b1e95e8d46809732fc39887290a4e149416384bf0976001c02586ab0d5a03cc0db89a909de319a4d4c52711260e5c41c8783018226a266cd2bd1b050006000837a997f32fc66c8d3508fe359266cccd9197e4af46c192bd08ea36da65fcce10a9e43d42c18cbf0b024b72670c5270a4a3384940845099c3351c66cc45f1a99) (ReplayFast.packedGroup 6 0xe0c2a7800b28124c6c9f691fb1e9d4b76a02934d25d9232696e8dec918f2bdc2de809326e6231c46493d2a70309643118af708554dbe5578893158d4d369f7936f269a3d429b7cf09002e4f8a54acab105d62a5257bcaf701263fb46f592a126bd4c3e11f8258a2f73c7470181ed1dc12bde049917b01261cbc393936f01263c04212940309d20b8c9b9930f15ee38042d48bed11262be2987cf01016a3fb412c822d261d4dce6f68fed25b93c06049872f0e4e4dbc780517b847e45ea9b7c58f212a1c028bdc72f0e4e45ea9b3c223044a3b9a987c96d25ba5084016807b246e1eb43bc8094a5bb25b41119420a2f7174c9b9940726cd3c060498fed1d8d37b66f68dd69def3bbc1118e609bdb088c6f64ec7a83a380a049c7270b92024c77b81c9279e4c549ad841f0dfa152c2a885530c4a0afc11f93ff20ed2ae6207842a8127024c3938ef703924c549ad9425083e152c2a78ec725da3bdc9ad8093083e152c2e48625047e3fb4958938d0e5e504455c8a9e9def024c215862304b125d6397872712e93a762cb840f0c492a3e9f38a8e9c7b0abc15990cd21d12ae67a88319055a4332503ce19272521964f0917a85ff16b42d58ca481271cbc393842508364d6c2a785510d02303c2c08579014a03247f6823f0e06024c15b936f07c21cd416f930b1571024e397872726b61a04381841b181e08fc7f680c90af202941168581084a17242ee873d0e760b8c77b82ad1ea20be409681b119fa041427480b50c061cd428784d1093e281ca088aab0126509c0fe82ff1c7a16a471040938126508c43281fd036a3a72503d411155650543a58a070c5e4e045474ef78e5e4d6c340841b181e03242c0857907c202942a8854f007e0af4987813b05f24b72432c2ff0e9616a4315886310ca421c3e8839727d62ada55cc05d12e527868b692da85ff278455c41fd9566276c1908aa2812725b4a119421005a01ec0498775208a07340fe82ff1e013bb677b8ee908ce3bb29ecd14b1cd14dbe9ec91c726dd499639e873b24c9509e6eb821f1bd950962c0935aa84725b410f94219cca07c47294edd9ebe07c476e541f8aee3d9aa0ecee103e23d92a0dc0d108d2446a9e3c3e108364f1a76fc2bf05920af26f5cedf1c0237ac0f78df09dbf506c0f981ed1dbd506e76881f11e3550662ba85711ec9505e2cc9096a7c71cf439d801900ba4f8aa0ac9e117d5504e79d8ed503e237d2a08cdf31e5a07c4769540f856604eaa06c4a9186d502e17b8bd0a01b1cbc3938701254219fc8974af79572224c57b500597b6224c6214ffd857a0c649ec4ec787563c249f7940909a23b1a7f6c24304b13f8e2d685ab18f925b677981f11d9925ae817814092cf25b44b584ad12cd38f622d84731c793f6e7fe8fe31fda11747ed4ffd9ffa116c23990049ffb40342338ffca8133c249f7801908a91f7601b847f0fb9501e1578700a77319949dc4a8f951e28aaa02c6810b092a7e54f8a21155e0cac5c554038e5e1c9c382517188364d92886c75322e245f2547cb9506562ada503d10d140e0cdc190889305da2a3aa00c4ef18b94ffe08393ca953f4ffc19b8321153d4ffe4eb831f14214ff66048e9d17ed4fee2598a42a7f3318427c8a4aa7ef0c8419b8aa0a21b2924509910d13b126be3a789af06b94fd61958b8ca7e71cf439d8aa9a43e11424f0caa913c20c7c50d510d863e44329f8c5a70c614fbe39a859726a24dfa9f6c73d0e763fd275dcebb08ce3ab2333c72f0e6a199a9f5c75306b92f16534832117894fa634982c2a5b71d4c3175157a2ae18b28b5d1b92109301e3a8916a92f3301c5b592db17b125d638182b3030114de0de87550a6e42248bb496f8aca113c4bc896f12d622dc4ba84a909e610e47fc53e7940e286418f89dea7cb1d4c3154aa9866e0c845544a07866e0c845534a05940a13ac50353e382be06c29b3cf5126ce43a29f0c69109194f7e1b5836907c14f769ee8323067628629eecbc9064229b29edc203242d4f66987828aa7af0a2c15e53d58c424f4c33f93bca7a71cbc3938701254219fc86c4bcf979e0c8c19d8a1c979f29cc1908bcea75f1cd49d752e78e9a12b49738ce0a7a30a1c2b1902ea79f1c9c29e850527454f361dd8e78a79706840d4808b205d4e8e2e8840b07e90c1e39e873b0ba6086c9d180810361062e0c58306a24319bc25984f722414f261948b8c935f4a2c35a4995935e0d044ca53c78b2e18929e2c67f0579478e39787270cfe1c0c8f1850ea7870c9c1948a3092ff0ccc18e897ea313141c8c453a98e9e4ea258ac09d01362c52911d28b24454f062e485f6945313b451453bf837a14da9dec5c9277717d42b452e18e9a1a4425692e0a77303a422a53b78a0a1bfa9dac10521dd4ece08282be873301341cc499b83764baa4c4c989066a0cec4be498993120ccc4cd504d8ba641329d8c3a700c14ebe20791fea75b0e7403053ab820205e2996c72f0e6a4cb29d4c74318154e9e1938b8aa74b19fc13c82b6a61f1cf439d80e1261d4db6397872726d94e8e0429390a743156c2b08624a73f1d3c1ac539d94562e541978c0aa7370c8c5095399864628425cbc59707652cc632d828693f727ec5988b97064e28b29cbc74d0e9e301a727c0a300c100be016802f1c9d386670c83c30792384270ccfb5078a38629cac3411821)) (q (ReplayFast.packedGroup 6 0x2b21adc1b9063e0d6a8a7c09f229d4c4e30881d9110145ae3aa916aa61f071c3ac906520b214f428293b8a13f427c3e48354a2d706f48b54f9b8be24eea162c1b905893e467cd8fa708ce3e42985c2f9174545e62748892a0af035482b83ea858b45e4060426584ca0b12848c751244d423e1f984148f6316a43a5809b21221ec4847530187ae3bda97fc74b244e20dc41c887510be1abc97ec7190c61008601083faa573125402e83b0a543182c04d91c8a51b152c2a793512636115400c83aea4cb19d43378b3ea4830eac9bf91e58b361cfa8f1d24d0b694746866817aa38316048204863895e218a8dcc10301fa0d4405681b1029e46928d5c1d10499465e2d393751ff946368d582e0a2e3182c7fe515d86520cd45c8514383720d6a87cc10503013ff63a593f081f718448e080fb0471222e290834b0c22222c11c48638c121d2c2d3863110ba218c40a8ffca00b45e405f49af837226ba7fec7ff09212a8e32c844e939b27347fe8a87063a2a8a7fec331063e2c824e6cab3139a2cb27f6d18d018503d630480f49de7431c09d42219de608847964f7b83aa046408e93d09e13068c0be4a7f94fe4a345464ef780aa01d2774d2fd06b939b60cd81a325a24eac084922c9cab00f41c14e3d8baa0fd20c5c7cb0f8e1f043e1818b05893796094920120b22e1c9804cad8e9e06f484284b7237103ee3ff87b48097012c6ac40f58ea6465c1ab400381f6000c07a4ca58af215542db4bf384523bfa5c7c80925a2145a512ca25171e0cbc5f94a71864629c264ad3dd273930ee2d5862c80df0714082806f02f130e696c86ae981f15c492040f9806603e2603c20921f130163a693a898031d2c9cb49718d8e25c241ac61110692f2e01892b8978b1a6c9a34bb18d964c9a5d1c6a126152e1e2cf92fe96ef048c8f24a09869647424b9d3df12e528165028a09188a129461d4b6da1aa18bc17582f709622e0a5b1cb6d16c62fb25b6c2eb05ee2df25b1c2ef16cd2ae655c82ef05ee2d9255ccb7705d62f7254bc40f1e1129a67ac81ef1db528b64ba8f2e94132814259940c940b30b461884ad1851280654b81d914ed27b672d82231dd127ae0fa87a30f9525e65f58bb10642292a4bac97912e9279e55893f713b125e611282211ca925d69b38e5892df021418580e502bd189609781b08b1f163c312496787364802496cb931d7211d422d8ebe924300ec1c4482d80a6505a39dc82d0fb1024e06380928d732f8c19b8a42809b01340e540938c76024a2cccef71eb5061e4648ec68127024c0c3824f083e303c9b593a126ca1ae42cc842526ba37aa2ccc599277a3fb235cc093030e093c20f936b181e1cbc39386030e6a0b8c21282f926ba0e0498793151e021414a0491ff1242177438082b31c7a5044496873b0d72435419089670b5a16ac5e54967983a16a45d1492da6d6502460783811466387c4968a5b094e2982490c92112ce387c86a873d12de32b42538ca492df12d42578c9492cf307439e90d516ca2f7434986298b5218a2490c9211c3e43544968a0b13da29bc1a2875313c206148e8492d896a12bc52a4921940228d451e8a3b146e1a4c2d484a90c511cf60da89e08e77379435c81f11cd91ae6a088e650a5f059c74c418781261cbc393824f030e4a84380935f0a5e04fc39a82b11bd6466c826462f85d60bdc5c3452f8126061c39787270e021c1433f81c5049e0acc1158f011c7a433491880c525064994273850e89cb057428741878126093c39e872f0e761c9c2e4818709ca106c8b8862526d64e8485a90f31bd513960c380930bea093c9c6842b1bd6450c8ae4187812617d42ee81c5049e1cd417182f926be4c3c297822928222ae421580c523fe102c0c384e91e02139431786b917b22ffc2578c088d73180c28792ad178a06d452c8a39096a29aa317c6030e6a224c61c8f7b271e06dc51744e58126071412785dd0bea0be49af930f0a5e2ae421580c50e6a47fc205818709d25044171860309ca387c82089e70026478c35c89210c5e2f140da8a6889cb40146ce862f17b1061e39787270c061c0c4ba8edd0cfe0acc1c0926509ca061c496861b12ce25bc2599110830f3b7470f8f39030e30b2490c97918111ae630189431b3a24846068b6d180228b435c861a8a5f024c17c930f0bea4d7c17185c90bba093c39787270c06106c312936b227a4f1c4f3870312ea3b7429794111c7a28149fe8c77068a2f145b18753030a06d48e889ea940b14b49fc89e117ca12b42528bfa93cf071439786fd25ae433409d81a904523ff2297c0930b920714127841b0c4a44f49b582f905c6177439787270c061c0c4ba8f5705660314866926509c6061c63b862f1809061e6038185030e14bc0de81b717d628148e889e68c5f27843a9862f036a21745358a0910ea16a49a44d9d8ea23674989530f849e413296ec321175d3b7676e8dfe9fdb1cbc39387010cfe4a841279417209a016c7f6515d8c461cd40e89417209a186c02d934aa09b16640f24fed8e7a1cec393873526c60b7c30d8599209a08aa5b1ca0906422d8a7bdc75122ba18ba5e2c9e1178930166028a2a980f301c9fc49e193c24faa780c10515ef433496848c78b8617147bd409395ee16f4780809328061cd47f68259261e0324062861d0c42188c9c0936d0a0a231c46492dd0702) (q (ReplayFast.packedGroup 6 0x3a54a3980d125560dda138c94706da3d2c03e8567006a0dbc7a7828d0abe0da487e84671eae3d7479482b11e06194c06b85bb06f21f543ef87b90ef609c404b8321122516ee2ba85711eb63d6437e863c8acf0da479b4559818e131ea1c855106d215641b584c72066387a16dc27505b60b643969450898f50e42a88559098e159c2dd8dfc91573d640f88eda898f37f426382f928723c5c2a8855903e640cc7ac44c7a872238c26382f12895131e1b78f4f06da3d2c4718f2912260c7445584c711fd16ee76d85bb03e23d62455c8e3066a250c4558939256224d2a50c60b0c12527e46d949112814d3e3478691269e252aa4ed07106f550e61b5836907c21924a1c4ec59d8a11a47ff549b8e5a1c027bdc1c1004600549098f7b24311e462828790a92f525c0bc492f8e961e1e04e86090b521e1a47fc36d06de23fc307892ea933489447a46e39d8e3b743719410a92f054414554958f0a03023c8c36d06de3c42137d1a90f2209baa49c0ef0cee1e528fec50723f9512e013801d00460054a2554918c460dac1b680b1082940267fc8fdf08ce4022a47c36b06de4a92a46c75b245147f60a991fca91747548cf91bc8e1302c43845489837e4862a43c33b24a9496692a893724b11d9e0df8766a90b13f4524548386464482a40c4b709622feaa3fc57f0bf53c2e7858e9b052e3a2a785c29505423c2aa3ec73f09b2518aa3dc6fb0dea1cfaa3cc4091cd151de20e92cea6cb0b7c5e6c59b0d4249b23fdc7fb1069172e9b28f3e8b9317242e5873e8ffb027c30887fc92f725ec538ca7114360cec5e64a71864229c2a3ac0e920b151ce79b8f4f08d23a52a38c65908a95066a0c8f3d0ada3cea8f6cf590d4e3d72752c19b02793a7e8f694711d3e11cc752547188ea11dc7db40a986a202a404381b09f2f0d045cd4f8f9f1e11747cb546f9d6211bc7564f778d4a3ddaa36ce99052a3c1aa35cbe909662f8a226cbe9095a2f92091c36b073e048c24f844d0ad151a678d86a51e3d4ea632c93a880170e0c0058380a64b080c1264b17836e13bc1cb485b85de2c5a372c1bb264918ae372885b0c55519e08e93049c7338e4001531f8d424c7aa19d4332215519618b9282a8c74d3422a538da71a1f9aa30c083081a0fda2dac5570a9e16d2269c4d31c79517e32485bca53b19242175041a53a1024820800d001e49fc1d7545d8cb2516e2668454a8b312a435b5037a06e0fb2931c4f911253fb60dc833701223fb28bec32122f91a162a686848afb15f49315255a4aa24dc9e18a0e8c7b15e431e85f6a8af11e495d54558aba11528e1c5272385514e8df828aa6db153c2fb40c380724db205ec0bd030a030a97ec74b0f961f3443a885f25fa1adaa28c1a1062d513e0f681f10d6d4d663689358a2b3152c8ac528183ca078c2aa9280a2af455c8a3544d834205e29c1c6450bf93fd6058934d1fe9084e109808127054d1e17b9084a65f133c227532ba68e4cac997544b9226243c014544988723e7aa23c5a903e951163a4874f1901510e2e683fa8bff15842a985fea883089472b543fa772491415b541f8ae2507aa1ec5790bee50ee2aa854d0b6d50e62ac85510b6d50de2ad85530b6d50d62b085530bed46ae0e991aaa86741645b75431a4022e1c5d142a585e60cd433882a484ef09dc16c542fa39e05e24f6c9ed1e7950b62048ddea85700cc0b38096a8530cbc5c65425807249cc0ba905c9b5704741a7873f20fe0b8417c830f1b55508e5218c6509f6317aa0ec48924a550562ca8649212950361eb92b4a813160492d5089a12242249f550c182a6070c283817c904713c4446479989e61e623c7c4f321821e3c44648139046204a310c3510c421cfa0adc5930755055e0ad8156a80f020c1fc5405823e4ffe0df813a8e771cec280539f8dd2469c9cf53fd8afe17da9fcc51f14894fde0ae86d7062d363e6de84691b1d4fc62c9926ca7df4a2c35853ed8aa61594341487390e61aba9f3c58307014f8e2bd8682a7530db42bf93a8a7bf371c23b8d0e82af055c01453bda7764ef29eed3dd08e611bc22e8d89099a36029eecd8508ce11e46da84cd1b85475e8eb8358804300842b453d38352128a307c15d0c1d1b3e36786d30ad14e762bb939ca7a3164434c8568a79f08ec5c353c788f2370a9decd0b08ee370a9ddc46f08fa341a9d4c5cd0ad10fbe01a83e90fde0de203fc5210a3a01fc2e383eea74315542fd43e98a4214741f444ff8a3a146c27f539d88ce4e72899d13306f54e761bd9133272f147428f864f087d4e4e28e851f08ce193c9c9883c89ff1b7427f5393a26610fa9c7c76107250f9e290851d0b860f9a938c5210a3e49c29c6c81d09750fa603e83e8a70300dc234837722664dca9bac1690a014dce28e851f01a21102415c3e90fc220aa9b6c0df00514c46268845508a21a648ff406b80d641da1f6c5c307d903ee04f80fa86ff02241bf501780be4db20f5d01703d5468e73c8e7f07723a226fbcdf72622468a9b6c59f075d37de7008df5077237da9b3c69d09414d9674882991df94d762aa854d0b754d468df8284a6634cc49958b370ce230c2995c66f26554d36330865d0e7d4d2e34c873f0cc2128a74bc47908fe3a5a9a3cc65168619c463146578cae195439f522383721d3c911835ca19306cc86451878372461a993c1010212) (ReplayFast.packedGroup 6 0x256e04e88d092af06e49f5494ba3ba21e24a0c8c5124a0cb447e493d85ee16a41b5492783aa074c189831503461cbc8d5486583a216e6a108dd6804b06a4126401b91b2154c2b081d10ab6074c00d8253049e17ec4668425018e16e40c3401b91b2009400d45bb84a210ba00dc927113a006c0e9801310ca16ec12888cd00ce37b43228e0290cb251c2174025913a2364012894b10ca1d2c4ae4865915a25044b088d9128e24f4304809d03a6219446689752191219646c8947127a18240d981d311fe243c480832110ca253e2ee822a928323644a3893d0c12189c04e81d30db647e4a1a894e804b251c4a0850b084650d44ac85070aca009422a80130aa640fc4a2896103a64fb47ed85e1129f08ac46649419282252e2118958928f02c431191aa928307540e881d31282251c08e918c928f07540e881a905c21c948824941927a182429081c3113a07540e881d311e6250412681a30a7a4ac43a0872312c22574487831b0d2606e4176835d26d224024a0c7272209204e409888c925b182496d49298be608aa489c1d505c6242e08282b4920719242db453582ba14d247fc1d503a63d4230ec61d049923463a782c48ddf16a446846ed8dde1c2c37648f5871a1fe440884070e324bca475c74d25d101be00a806e91b7188c48548d1837a22ce304836a915f08ec12c489f979a41fa44cceb9172624b4762489783363c22440c74925860d5a414c335149d1d9627d88928ebf07c476c456388e611747ec445988de11b422c8fdc8abf13cc27e84f9196515661978b328aa306dc0da81b3135514d60ea81d30dae0c6a251c1d304ae1246322822a891b139c27086cb0a2d0dbe00a81a9015602bc0a080c302790db61b68335066629721b6cb5b067627da1b5c753258d0da62bb837a86bf0e346f041138d2e44fa088cded1c05029e29a919f1101008e3978702803b19d41799222802b00541da894f0922257c489835f06d20db41b78903128e22644ab88ff0c1e4aaca47894b12c61a442ac889f0376225c41b8815101a007424788af0a1e04440898fd91d0a00d4048808d0eca1d7c3bb87d51f7e0de4a15857709090076248890302a2236c4af8691129e255c47f92ab0e9a251c48985630aa20dbc40a880d10ea44fc47a93190d1223ac33a8fc10d660a6c2424015929e12444af891306d60db41b780151206255c47f8929115e183c9558d950a1e20fc6b087d1244a047c47a84a30d261c94468944b066e20a200ac0150382253c46d849112be244c011855f1206255c47f8929069a471c0a880a7255625044598837102a007410e8217014a201c4a58963269e0e34246401d9226007200ac9130029234646d849112061b344a78957128e257c46887030e0a19a42f98e470b4e256a6b0c91306de258c7fc494fa91e257c489836f129e258c4a0841d082e256c87a89290b4e3fea4a7c94f12c7251c80e88fe929f236c248894f120624a44b191cb115d258e212889f12260dbc00e80911d05253e4a7838d1295253e489836b06de3fba49ac4f71285236e4a3895f11b619bc4b148ff89220db41b789030c1e253a46dc5630aa21a0c4898f5c91671d3429848898d9a445a3c8c7570d9a1e42411c72d0e051e4632287008923257c44485630aa21244341891306d60dbc46d879123fa251c4a7866f104648944a584391ffd208e4a3888911b61e444af891323fa253c47a8693104623fa3c8c88928960c8c4af8791116619bc2b1855109221a0c4898fc691b7257c444894712ae512c36181bd2905208e89f881310452226248896290530bb4414479189221e4436189628f2312443c8896309fa251a3c8c49112be258c4a38743065e19bc37488890fa2462ca25449189220dbc81688af09221e4448989471ef6255a248c34712be45044a7851d0d8a236c2488d611269211e3488847111935860a586c50a3a0d1c4af836b06de251c44f84f303663584a1c842312b651443f68195111a043424e894aa873251c489836b06de24a4a47894b08720e347f74491922610a4212895b12525284a2888170ffe124447f4935926a450246dc94f0d8a14748a0834712be0dac1b789412922107420b88db12b624a4305874b0b4e50e482454518e960dac1b794a1108a50e634886932932252a8a0c94f12ae512c955895f1226450441f87d1268d4aae2758946a27f10e498e4f7ba27e512a2acc9130ab1029e29492ab014e024c7bd52ef85ee32b24cdc5ad05de266a955c36b06da130a6cac74d1b2949de13a82b4a4b30bdc9774eada02a3ab422f8fd89f4311647544f8f9f1e11cc22d8fa0a28706fc87ec1792067068409e47d7837e4552261c0a708290dde26187d706ed3d2e2d490489ac3027404d949e92733f0422d8fb6926b4ac4457491392be23fc254894691ff523c4a548e388be11d47d747b9a4ee450a3bac1b5029205c233cc6c10e921ba20b9c09102e516ee12980748acf069c39f45418c8a097a263c1510625111e7dc83b91f89009e28f851d088d007601383b5098e031c00ac4c7003a005403a42718c8a17da04bd48724b1009e13885bb1e520dbc7a7836d1e960da479b80270abe0054730807d0a8250ac04b86791d2915063ba877b0fc21f7c1bc85411ac2159c7ab45bb86d23cdc01a8e608acf15dc2dd8f5c84e339841b78f4f0ace0a341b4803504e2))))) (q (q (q (ReplayFast.packedGroup 6 0x15a2377c5a7246518a61c687fa8bff032c6aa81ef1a49159e0d285668bc706e41ae45bf85ee1bba2b1c46f0ac51586349899a84cb06f4844410f821e0992251c09d230d08de0e3823687131d549df43538cc24cba1a5c57728ad01ae08d806a84ef048413b430587a24102056c015045a006c05642e796da281211bd3af189108c63a19308845f0c749e14201829a4eaa0fdc0af275906160da937081831d3c9a440998aea178a010c4751c71004e0e980210026226c04c4021813200840e9892911990266009822f03a250dc11840138026233404c86270026006c2a98561118207ec2fd81d312ea17fa04cc0130132256406386490f0e2332009c013013200840e9822b0bba09540ea8f51003624044878959063a182c4f082e711cd004e00d809904aa08dc48f860b018206140e9822b0bba07540e880130ea22824478931f023a0b8448b89230d1e12b43144013802608040104237803606f4182860b046d0c16009809904aa07540e980211ea2241c4bb831d0a1643e4476423786a60614009802103a608ac2ee81d51ea2006c50492b1030a006c96d8859214208dc1a981bd03120d2c0ea81d1120a23e4181811d05c21a3c2df42e79226004a100d2b11235030600981d503a20b8c89688f105ce242c4704099845e006c11684a2802722b400d80130182220c1824013860a095404c802103aa074c7a88013045608043bc84e90a0a0e2437e890f12b224044a6894522fa0c843e78f211e621e4c23f87748ef3074411881d1018e21940b68edc860b233401081d503a63d44480801b03f622fa11cc759236108be00d80c1845a097204cc90f0472030411788a1013207540e980211ea2006c1a58cb30a361d5411585dd060a229c45c83030c1616fc34988ba860b0c84480423991062282060c90f03a6008411781d51ea208e445388a5063a0304451423983a6008411781d51ea20c8419988ef0182237a117c22f11e622f445a4233a2ee428c11c422f92a608bc0ea81d300423d444808147115908be48788a922ee1f1c3aa851b03a2026400d822f03aa3db411981d300423d441a58901060a1de442048a98a3607540e8931f0042006c1a5890f037a45dc3e587cf10ea065408682d905c20b8c392872d21f613a43818669129233844ae48a1919a026400d81fb11810266487809903a6008449488c1124e0c8418e88a30132074c45c894f0036182c45b81bd13c20bac06088a4813322a40ea81d300423d4400d822d118a235412b825912c61d5404c87c721422282460c1d503a600847a88900915307540e980211ea2087445488fd12c6249a454c8a9117f0cac49348bd83b2006a454c927063e22a22ffc1d31de9008601088bd043a074c2ff48bd917a008410e81d503a60ce41a18941098e22a245ec02103aa074c49288bf063e0cdc45e8908917f008400d81d3116a076447d88d9117e242245ac1d11da522c63e783548463031ca084021803608b4010823104ba220e0e984908a6b1924a08423184aa2322100c5530ab610946df40218042006c116825708520962010c021003608b429a88c511ae230c46a8749064645dc3e390a10402095c118914f110508c6850801b046222868de88838842234a118c1d503a2006c0ec88c111aa146c118923b0ef31a3c375c11d05c114d62a9856103a608ac29a801b045a1596322825c8a6b09542fb409983aa07441ab917705c60262100c01b045a0962010c961002a07540e9831302a21bac46c88831162006c29a88a103b20bf42b285530ac2156c115802103a2394c3bc81d103a63b341008ed68ef323dc3d6877903a2074c76688b51da923de0098388916b00d492b48b18dd60cec487488391e20cec45246eb80361bac0ec88828dd707540e9831302a20c5435d88d90a6a23c446088f7114a06d427a894f0dd5220e17e853503aa074c189815103a23dac0a2801b128e22a445a874905d60d5c3e787c70fda42848a788b11106460a458c4f11161251e29a894709fa13d44b4494783a23dcc29a81d503a60c4c0a88514924f074c77348d983aa07440e9831506261cb498b48bd898e22f22ffc5ff145923262a9856103a617dc11548bf83f63b9a04cc2eb225a23e200dc0990036254a2d1c2510861026646c8099014a093c8d585a3124e22fc46288fd12820c9404988e0917f22fc18f83390662242404988de917f230c191831d11ae024c45f45a391b2026412788cd121e236404c80a52356031c12782530aa6168c9ad895e8b47236404c91770f9a217c3aa80a52356180c063824f04a6168c31889588b47154c0e881d30b4607c4464935b1dc124565348f1691bb07b476d489d8b5218c23c3c1d103a62194a13821f12d9030617c81d503a244b204cc90f11b2026400d894703aa07440e984310c32094412689f70346066c0d4901b02f213a444982e305b20bc408282eb11b9026646c8947013203040dd8915113a247c3a894371b2a018c3c389229b2b0744a08489d8132074c46c8251118a226e3228a2c8183226c04cc01b11b2251c21891770f9e1e140de88d903a2074c30c82510c8a19241268099113a030403181d103a63b1c46488cc9ac312cc29942c5813a0b12659c8b7064224125c9d3e522da4b124fbc92712c62314454832b11f9258e4b188a10642230a4b1c31f066e229a4afc1d30221) (ReplayFast.packedGroup 6 0x18920bdc04b02f527de02593508153012c05445c9809617224e4c04b28f926a6025946292d7012ca444965809651ea109c04b0425258602594528c43012c3104949809636aa494c04b2849235e0258aa89173012c9a54885809636a2436c04b23c51f7602588b88ee7012c9a646578096195a3b1c04b248107ae02581ea8e7f012c8b34731809649ca394c04b20b91aae0258db08ca3012c926464f8096430a2f5c04b20e915be02591be8a53012c90c45278096487a028c04b00a1148e02588848a33012c8794489809641ca222c04b2101110e025905281b3012c06c438f80961cfa0d8c04b03610b1e3a19338835b06d419091d7227506160da8333213e06120cfc1bf220604f203cc04b12020eba025c04b076a06b2025c2c700f2146402581ad07be35642b8819f1b6e506c221419f858e4afc6848079257a4b346e6819f1add0b1e16380790a4611121b2c64924350b1e222852709120b1c1c7836519d10b1e03c8445076e149c24482c71ab2012c6b286a50c9d111622285188a4f14a403c8523876e148c2938731140914a603c85191ab214a41c78365257e04d467186ad0ade116c6a3456f8a4e325a294c0790ae21ca41db837100963364429911b0bd61f5207dc1d901f50a6617b8bfe80f301e428c85230a520f746bf407980f2361a0d6c6ab0a31069e59d84ad167101e632882991b2224a428c80630096069c29185270a5206b46ac856f0d4a01e433d8ca1190e281443380730ec62724436809d11ad06b632882990a320f7c0d685230a4e258465084ab8956325a398c3df0a3119463988d348c9f19443ee45199a9a14640258b4b0c9e012c29185270cfb12cc2548b5c8c9f012c29185270a4b2d5c2568b528a33069c6a985230a4a49d4965443d847608aa1fec54f0b6d0a6666c82991b22344c22d92bf1b810a6666c847308ba295c67c41ad8a46149c502419f8aee0a620adc5570d1101e61da83c307f9012e03c819f035a348c32d828d02b610f433e804b034e354c94887311a8e353422f85270a5250346a38d3b1abe34d41db89490aea00dca4e419f833e3312221c36519d5067e0ad8d5900f207c4025415b80f225ac0d6857b23ee348a03ccd6500f234ba069c0531e8d01e6150843d13ee34d41508cf1035a348c4b58d4d02b61f543b080d31a32165416490f700f1056e4b58bcb026a3312087c03506f5034e6a689a913ee34d429480791bbe34ec1db894880f333144d489f71a6a00c423381ad1a4632f4327867d12d6067c29185270a32337c6a68bcb078a1f543ef87db0ec220043b9881d02b6327468c8c49008e435c16489651702110c1c98c9300f201a434980d3021e02740dd8d2082b725240ad49f7854233c466f924906c926a66a3867d886e4af495f867c92d7067c6944737803e08620d6c19f051a34bc14b82951aca34a421e857b035a25ac68c41ad84c21cdc0d681d705c20bea0adcd3b07aa056a481c57b23be155c481419f96da0b8c0d6819f0e6e26a40eb82df172526a65b682e3009615ec4d48b6d05c606b439b89f724220b72624cd47091232725c9c9f702792db66b2829d1a5d29a601c810a93ef40a4691828f1a5d0a6614c8d42935334a4678829b1a5d21b6394886c933718fc872415b8a4e14a40ad43fd87fa149c2948d871af60f2495a8cc6887710ec6204977806e38e24a4c48920f119f629285271292339c6a346518c9e19444bb8d468a8f19f42a390b692ef4b346914913922628fa4b6c2f71a3525ae324912292d329644b1ca55095a296a4b0c5230a4e281425b895f895e324a119c09f0c2208ca131c4ad194d062e34b82e504c6062c1ac495d8d221d2c7a5495984a22c42493c94f12b231c20d3c1a7124d256663d84f118bd069e274819f034e05fa4a7c94f09ee13ac63a494d929a293c2768a46929f31942768c5c929b13bc27d8c74921324245a6494999e226a46b249278a4a249c4a3c94709f250024a3ca4709d6290a4a2c55d0a9e17ea4a0c6092091034602380d09253193c3288d83259a35aa493c5231492148c9728c5e924b12cc892492385be0b8417c8288923f0e0c1c0800d0a960eba48dc6230a520d447fa46778cee13f4374491785ee16a45c94913a7322882487c6972639189604281370c4915165c3920081a3122406884bb10321d84400854492174ab41454909a6ee2d1a483c3b71d0124163bc813a920301746e946e78e8a19c417986e7234e4b1247ec15d0dae48bc229831691f702448cc417b80a205ea47cc0890bb2085a47bd10702f123ce144829291e33cc414c8efa91df02bc01448ed85f2479a473c1bb2241082e00a820b254615a2470c1bf2899237e32c88d9a61a43a246bc1bb21fd235686e82512505156e2ad85950b26018401448d39c9e00a2466c6cb0e011ede3db887c9193165c8f248139026044a00ac0151f35231600a93d48187005406146cf802a1b3a461c01527a1055e00a815691830054a1748bf802a473a45ec0151cd922ee00a9326917300548dc48b7802a42aa45ac01512d522b600a900c915300549e5461b802a186a453c0152169229600a922c9147005485748a1802a469244dc01521b1014600a805091070054808486f802a44ba432c01521511fee00a886e8f0f005484c4125802a04923bcc015205d180600a8600805300540144569802a)) (q (ReplayFast.packedGroup 6 0x61c299842113ca4c846b049e594f627945004a7b94f62a6c0ec9074a1332a2c19989dea1134ca457d4d6183fa2aac4f2c9251ac22792840c74f0e922bfa455c8ab1bf929de566833b13ad277619a833313c914ce27489dd11fa07f4892853313c9280653b8adf1402453a82ed2f9152933ae6f981ed1da508ce3248233018e2bce7868f2d03e637ca578cf0d1da607bc796423384a609540c38421084e10a40638649046650445c382d119d63ca2576c74f06ad2ba69008ae795ce2ba457c84a915e12ba682e84a515e52b9e5768ae715d13e0e08380ff005134266848b4a846708cc5038f83282108ce5578a7515262b1c1198ac0a0f3428c8a74d25819634940f68cc08287050c705507594f6453c57250738d4217aa835c1d703ca14660658518a0bb12cc573c4ad15cd2b0e5618aed096e2ba2829caaf235e2b1a820c6c1110140be06285289edf232475d45458a8a4c7a778c05d0275398e7da8e1103e23dba4fece63043e3bc24f8cf4113e20ce44fe432b865627c280ec31f066e284a808c2bd201b114c44c49ef863e0cdc4f74eef9e52398410f8eee9117055c671409f813e222a7fcd497057928d627d8a349feb07648a74e8384ea3a0a7edc94718e2317c2798a489fb313bc60d4fcd8cae1a0a0c3c645030d3e2e7c58b08917322e49b385689f7f00dc7264fbb8d3a168271cc69d1c7108ce0ec8232956b0d340d8485b956a216a533c4eb14cd017602e811f07653bd60d082cf038a3aa2516ca2d1cce087c77a4fb9844a3c8a7cdc54b0aae1a0a7c5c1d916e13e1e3bc802901b204f250fcf4b143e283c1968a309f03502c60f48eb968e250c5954311a10a0b9e94588ea85a7074c09680d9007a06c40308085005108860f982211ec9084e28788cd0a2d061e0638421084e10a412980c50c9218ec32580c905ce084c0888599030e405c67c9201077e2812109c34f043a3e041098cdf06220e3c1688f7a842b4c7c80b920084270d3c10a82130bae0b4a7c0d0c519bd3dce7ac81f31bf90b9e064863b0c92031c1298429084e10847c082e71ee6061c7c1c1e52582078a7b9cf73069a061c80b81e50b3a3aa46fb85eb02a235345164f7393da0bec7b98013030e00fc0f1801712093dce10e810512ea28b47c18a9e85cf3dcc173485b96960bdc42d42e784460b9c2cc4f839c060f1c7b242239e3a395c1118ee49f0319240638253043a3e042aa8217002e078c7bd4f8183ca3deea088ec7044a16e27b9c0c9018e42727b6cc1b21f62f427b5c5910d45287e18f8339143d3d2e19b834306562e6a7a3c7570e013d1632b856f05793d06198833d067e28c2799c663056d3c2662f889317c53bae5e8916b18353b866df919a9d4b06a47524edb8e9a44a49134ed989260e3a2edc5db0ad12dde0428218824749bc0918b769daf15e42fd4ed590ea209273fc74b0d6d376e6ed93cd1cfd39bea3a9064888b0d341c784451cdd3b3639c81ab094128a627d8a289d93195c90542d385a60e3a762c04b07653afe3b990e69d77012c1d84eb9803e02ca758c6570d12152c3514ea980b6078a136c26d050d3a266df838e804300dc0104e858aae439a741c2f923353a0628c81e89cf311ec23f8f629cef11ec5b64e7196da11fc88f4e6f8da215a23a3d1c30d3a15a22e5c7470b960f0c74a93431eb939b62ae8218920f241c73b83bd1cf5241e1e189069cbb397479983bd1e7539761e183b71e8538e61cf85a091cf06ec473871323dd382620c910a9b5715546d544498d9e11226f6c52721cd378673786a51ce1374e6508ca709f6296a539ca7309ee29aa6e6c47508ee11c47f44dc191920eba6dfc69f0d3615a26dbc2190aba0a2a6d8c5d5071d36ae2ae86a29b533d6479b83b91e8136566fe8f59078e3cda09cc19b0352331c09c4ce980ba33a26c8ce091f020f147c14d7b810202ca353cd7b0d4e3f343548fc48d4f1a9c3568fc69b0f361c7da83bd1f59361e1db83c31f75360e616938b146935fe744937b1cf135ee7c58f870d4a3e0a6b7c1d7019615bc16a85c90ad135366b78d4d144135be19c8337147d35ae13d80289acb06fc4034d5f8dee195a6acc4150861354e2c085fa9a9b0d0c5ef4d479e5a0f1c6f94d43826e04bc0d848a7a6d6229a14fc29f1e6134ee45f81b09a6b1e1c37f4d2f8ef241aa675d1ff19d534a604580289a471b3c26f46018c02127225cc81d0971069e0d38b4a9a43021c04187289a370c2c1154d198ade0a1a26ec4dd0acd27ae4f5835c9a270c4410d4b5d8d96057a0d3cb5d034d342654689d1150249645454b5d896e12bc5ae4cf99cba3d141118eea99e33bc473182231ec133ae99f8acb158a12b4563415982b205560aa802899d312648f44ce79c2a0eec7dc4ce3810e0fea670c57924b5337e1a7811d0361336695693b8998f03fc08380ac814b071405281b091e323c47474cc585f24ed265ec157036132ce23684ba993b1d64282853c992f503c0a04c878926133c2688c86992747ac72a813a990f0e3c0258a96858f13f41634c498cde13f43764bff838e047c09e4b93815a093247cc23b11f1016e02d805703612e065d1845296db2db45c08ebf08f23aa25c0c46108c63ac25b6cebb1d9125364a68942955302140d84a57813a18248e4424984924e42480c3d70941012e02589009193012c46446258096) (ReplayFast.packedGroup 6 0x28b67ad8a2d1cc1479e4bd85a9179d08be1178097172147969338a5ca007117423b8e929d974794801845f1d95479622e84771d79478e056861ca3bb511c2d487a510f239fa1b3cf4f06ce3a52516c2251e5125d64ba8a2ca3af155487b861c905320a459589f506762d3277ecf3f052e3bf27d7cf3f1e6e117479a4f0b88e611747d748f19e1623c2414c82917de0d045114829866620a2750c47508b63a828e8ce8f239f11d47904a2f979e28ba36cc6d91191472e37b86f11d11470e64c84ed1921242e2a7890aa0eb173467e4e5d82ae139a5b6c55d167d2bee07090748c2b26a4367838e88fb18542d0446595f62db423e84649b5339746d451bf8eb21a1a7c6cf8d1e2d46f656585a9159146e62ae83f4a3634a9c2ae945a89bb13745534b319662196c55ac0e501c22ad41424b3d969616b42d48b3ca2cf3f8c8b3458b8ba20fea0e5c58b0395458e4de8c6117c631346dcc753058936c697d8db922c517462e88db09f3313342284ced8d0a4ff21a1c343066e2cca45cc54b19d918ce31988b89f1b3e347ca83b71f313e361de83c31f1946be2d685ab181936e697d8db908f6403a53bca77155d46ae204927f259d3b3676687469d130d3c74451a581264f028cfc5f11b7e46660498964a30f14240c04ed7994a3b5a6a7c30b1a9e0a2a8c1c69f232145f67f08ec308fe402a7ffc4f909ee28fa7dfc0351f7d3a5e0a88b3e9cf30dfc9fb928287fb155c1fe446188c23ffa5c5c33b171537366e68e971cf23a6a52eca1514ba0c8c5135177833a05e2537c5ab0b5a29ba8b3cc1f0b5230728b1cfeb08fa3f9a8a0ca4b0b5229322fdc57f0dee17242fd513f98c616a46305139836624ba897c54b274144a66408bed06762932893c55d26d928762d48a1ca24b2ecc890c5a912f140ee77e8e91052a3c827a0c1cd207649aa47dc33711f5248e08e8922803b12a400e4677868219da1b7c19b06dd27be21194769183004c46047dd837e1f724e9c9ef13a527767a089dc93cb1c944f249ef866227ba453c635114d1bbe3a586ee918b004c462427d8da209f2662c11d1989447e1ec93f0a23713342a683fb003e153c22a451983ae14623dcc1b30f71441e3a2862aa2070d04a4950ff818e22aa87ac74b22c505ce19b81728f1f0c9c3c740e781ce4c426f2c6a11bc943ce0df91d091474d8c45148ad802622b286ccad722d62ac27efcb0503b22d9a755cbed17de19bc5f14dcd9d563734a374eab9fbe3f9423e8eaaa1931e143d345db8026176a4b6c96d16d20bbc5fd50c3889a2fb2312c0810c4942be17c907ea15751ac5f649f9a15642bc19a833b13f13c1614b8f0485bb0b749b18124a16b004c45083fe9fbb3f7484f82f517d93f7684f8b2a9cef4e54517446588ca39dc7ee50af965e0d0451550ab94da302c1998b5ea1530db4851cbfd0682289a84cc665261a42ca844c743273d22de9b188b6a1030efc7c6488b911606c283ac0e5036109f613e8314a0bb12b462f495f92be3282829c013114927fe51782ef13fd350607f813c943328646a08b2f064e2e526a0cd4106662c8a50cca2b1a8228625d0ca39188a2f645d0902f8e9e06b26e5cdcb1e513e5e38388cd0a1d39c63a186710d613586a408bdd09662f4a2acc559163534261178f9693bf277c8684ba592260cec437c3211749176e43785da96072c0c0ec8b64967f021410d4aff8d22516257dd11f1ce244e45b64a9d8a562a72571c52b140a12ae25884b709552b0e4f98b2906762cfa553c52713512a76a1184f709f2293a549cacb155e0bb45494255955e095482947478e8e0e3a53fca8d1ac22a0253ecaad14fd13963ab86cd1e8e1c1415784e521d127764ee935515790296a3381c500b6029484b4a798eae1c1253acac722d62aba4f2c1d10e5a36fc24449df8e5a1d1a4a4c2f5213e2aea1fbc28d05f5021e04383f6924b196415e45b38b6615a23dbc01320e910a6171916a80df10a4037425593ae0ccc5414187836a0d72037c06f04aa061c55845338e9a19d48938924884f07140628cde84a70cbc54e42338cae477a037c233030e09544f2806f213e094c8b590988843337c6df894884a701bc84f89e5038a08cc12a818714fa45ac08e8a8b063a40bc553406f884e2794299823304aa061c049806f04a62b1c54789df15f217ac0da82f70e9e16b43478ee884a7279412a8187018e45ac171905c80df109c4f281c5030e0954009825308420414037904b152a29d48b58a7915f22a6457185ad03b203043db914e95372e1c45549e584aa061c2138935958624d456384b515f124d625884b3159514ce1198255030e2a6c49a908913ba34240c38255210208cc57f82f7037a0d743e390a10f9e421c4a182530a66108417c89e4926b08cc12a818715f624d484fc2f105ee2d2a57dc1c50466061c12a801300de04148258a9522d62bec1919155154d2a6e1198255030e2a6c8448aff096e109c53b4aff93c60cec57f507986424a1a54dc233030e09540099075084e2a6a83ac1c500de0414560c8e1027529f612a818715ae45ac17882eb14f929d65638a7515262b0484281d920f1358619d89d0926b24d4566cafb15de4cd44a14935866a2a2c49a8a8695372a6c566833515f612c45774acd951612c45434a9b959a0cd45414a7b8d9a3d1a500d16b15f114ce119825304aa))) (q (q (ReplayFast.packedGroup 6 0x32641318ca2924b4ee44928454a1df0224186821a9707077c5c1506784ea3a0c3968314a03b2fa496e8a48970704743ee90ee8bcf419c2f3473783ca1464366873696bb152c2aa855707ca3b8239bc1d7019607940f18ea90a32005c00c8b5c83e707cc7af42f38bae0c3439b896085cb407458c82f305ca2e0a943d0270281407658c8b6905d22fea0d7c1a3035e3dba505d01d27ea288a4ffc9ff05ee0bac5055281938202445244a9d953a521463d442d80de10b293fc2570c76093293cc74d0d5d2c665a58b2d05da2c62601c7870e012e165c282e5180549d602581b100f202ac0145273809606c40408028a4d71de403051819b7e41fa817cbd1183e28cc8178b9c95a72a1456d898f15a62ac400e8ad09e672f4460a89b1183e305c00e8b3491d713a44754e7ba5ee17a26eec4f9128537665f682f516552aa60408aa8929f253c62f4d7f81ba22126a6c3ab075a155494d4acd9afe2b346ee83c31bb12b361e283c91cf529de6a68a769587307c609895b17a1265620681b090672b3455e4127906607e48c040af824e02ba41ecf33039d026604c883c815f02bc9d84981931226544c0425984b22b0a833d06706f1496601480ab07e6022a7b9c083036138f690b92ad1c79026683380989ad700c46f84c07980e35ac18a42998c9249d47b9927524b20114128926b03ae032c862822324e60a6293ac649249a192492c804504a22e1c7c68dfd24d6075c06590c504462814939c1c719be3aa2935d2590c9201141f0926784a22e1a92cc6491bd544ae66f885aa103290c5f1832117513e467c78f90a0ef1dcc2274e0d8cae4f8a705cfc71f62119c7de4ce794ba32542598a2e839f0adc0e782be8cfb38348408e0a8613339c7d84299861250c45028ae321aa0a6417b84a719410a6614c8caa8a4b2d2c33e8524945f2f3c5174045a4b2011456ace55027d011611190c5008a071c66f912b152a499c12f8045038e05041ca926b20ee44ac20f8ad4a4df16ac57e526b808a109412f9267808a44ac83b8423038e088c8628cdf028210741ca90c724ce2ae48fd8e1ea4cf011489590770846071c0a0841d072a2b568638f8d157d1e3e4c78ad313b22b545688a85154206cc3c75259974a0112902ca43012226f28bdc4cf071d125e24b8deca25743146928045038e088c0d8811b19be41dc895917b0bfa1d6429e86f51d0237aa8bdc0452256097c11181c7218a34940d88ba5072a107c863907719be04fc73a8ab91caa37da895c045174a04fc72a80450c8a431469281c7044606c45d28395083a431c83b8cdf1cea37dc55c5077808a2e94a2f4ba3a02e2e8a832cafb050d277e3a389df0d8e1b2c8804e6f9b7e386e0f0907e99d300f43984ae98792386a463ceb1071d18be02e83e08c2b00f445a460199d210522f2c11f24024d9c0f4456b83be095a111c19b225507b62c98eba808b43148fc8223008a07b4037912f014907b62a080448223427c5ee82f5165101160f6924d008a24d412b8223047607b40884309957225b425884b50c5e3022111cdeb03db517c022c1ed23f204fc862804500d641dc052811d0a964584845404584be191412b81ed06120784022924d04be090c11d91f90222192c11183d115d1088e08e81d1027e088c8328e6f0d4241641c786150b0a0ac49029244861307b4022813f16de0f8401e8309037e050481f854b26090c2612f804503da2dbc322841907c2189c09f83090a964582184c04503da095c11d8111152a395c78e813f16de0f8401e924d045a0744862946703d2005c00c8ed10ad615342a783f915ce231c30084a108aa1cb418486db0bca213482292371dc93b468b0813e83db37ac022d1f9218a011446e859503d9252684f8949150101160228595218a47e40f6c0a52029050e1ea8060808b0f6c92c811f0c922b9c12f8ed703da45ec05a83b5028615d476880451be1496683b90148a4b14945a552578ca215a246ec8dd1e2d2e8e5d183ab218e166c16f4eff9dfe4d6c12651e38c46478a832d065044549367b98f16a3c702c41264e098476095a111ce0907c104460888222842308448f1524184764a02675c38f11921a8a0f6d17b19d608946eb81ed1ca548ee01880689f5315c42ba8fa897032e0492e4e759cea3c72919c1a30499087e10f8ee4a45b2bec145521984be486412b521fa55a485c2875219818a0932832c3e120ca2dba25cc7db0d4a12e273ad4411e1937866f08e748443442c1f0411184420442905d18523fb41645b7849b093a16749824e0d878a0edc70651f986a2095a6fed43103c62e1c0f2812726cd237646e8dfca1472bec14450158c92097a0aac15506292e9621283178846097a0aac317041e0552581cba5160530464bd91e70b5228ba5daca5917ee0c845de4b99a7d60d746008cb694cf157c27b8a6696bf4f245f74b2396460c8c5af4a3f863a0cd45da4a2f945e2e641978c1086830db48518b2c84b328fc5ef83411441095e12b806f04b13e8611f822a9d5b405475684711f4103e67948f5b1e9e3a547ae80f91cc147be236846f1e7d47a612182e0a3cb30845e8833b14652f6e5ee85a917b5293e5da8bef0642293a52ed1e514ba49e45fe4917984630c46178bd30c12245a51fc335066628fa36cc6d90761302e616889317a5242ea21890b24b50ca65ca83291815) (ReplayFast.packedGroup 6 0xaf439e81c705f2041c07f853d0e4e1d6452e8a0710de09745c98b6f07c23052437c41f084a245a2afc19b0abd1cf618a83130e46065c29e4633883e158e8f1825c8a5b2e4c12e44c78c161cf2230c77321d508be114822f08c2131c6d8845988b2158a263c2ad1efa09d4808832921e24802230c22f011608a40e3853d0e460c54a1e832986520ae460882e785ce11b42378fea865329b46089007201e11cc7f342e7a01611e47f042c990de2f7a117d1090115048e809825c8117222c17384610116048c1179127165d08be0c09027045236c400985dd05c6471c90183e517c6333482c83fd037e040c0bf88bf045e2d0c842916b0f9a37bc42f81fb28220c745df892d176d08be5ab86332821048e11482e7011636c423081230bba2d0c164822f065229544b18f28865308bc52c42c984520b9c0458db108c2048c4458c5f128e4ab4365920720aa452c26f834f05960b2482c8197034602a473490a304ba0ff420d8ae31155022e23082e70246004c11485dd0a5a060480d84c7037e03f4081817f02a62bb41948a29254e0bec3ae808b04c6470c27692d494532d6c2768b548653327c5ab83291452328a576c0130a5a060408181bf02fe22fc813846105ce17d42f88b43254e0bec6df82e103be42fc2a291491bdd299e8ae8bfd063a2f0a296c4610a59296664f8ca314b213d464d92ad14532ef43618a291941118617381230452299c6d8845988b2118423c8fd688c311642308fe494cf0ae45068a63037e05fc0a98a31968a13ac5a34a0da3de3c0a2afc24d04b90ca65918329066a0c745e442e78246222c11482e305f243e41738a0d055a33648669423045217748709055128e157a506c2e721f214b609182e30a5a508a4b1c26309f6258a296c2290bba3d442af8a0d0a5a31845f1913f22c64faa506ca4317c62ea41908f288abf2fdc64f8ca1176a2bb42d4916285cf43e417c812304520b8c15c8f7d1776157c27c84f714ce28c45398a0d255a479c84284b305cd2eee15c82291ea2444480e84f90966288c89283111405252e4a58e7e962f31945f18323175127268c28e1e81170d3c82c86a124024c7c02f81e7005222fc4e4808a85730ae4236846f1f6d0ae67e384791f61048e445822905c6048c15c8e87144a2c5c79590a90302409c80d8b2f12d6480c16483fd1db92c5e1718e87144a36c452a8ccd1dba0ff45978f2b162e18ca597c1bf1c092c5e7ab896306663eca52ad05905f518ce5fb917d063a471c5de42b98246222c11482e305f243e47958633055a336492190cd0572297464a8319165e1cb4868826312c60cec7d942b9a1f2004c11485f50be2438482a8bc1176a300459784ad2002324452a8bf517760ae458b5001823e127c7f4c72522d918ce0918f2b21f208a4171863314ba325433083150e5a43447ab88931f672fec760c4ad17e918ce15e888b02463cac87c8013045217d42f88f5117822ed47ab84ad0c6629545fa8321177518ce09682f90c663b0488a90e51db93b062de8edc9d0f2cb44498b56992b2fdc52c833b19452cbe74389431d82059c51341239116004c2b18c950302037c0df810302fe053c0a988bf220211442ae854f0cba47fc091805f0b6a3b72591cb23165d32561148fb319293f2e2598b4a9f67158c3308a6d1eae12cc5d94c958452158c330901d14d918ce0eb8b6f0196128439286328cc34ab49dc86608ac740242b18fe908b64002536cfc31f9611cc7d94a63968e13e44fa4661862a0c4c330930c8c5b16a431644e182a613822afcc95255a157c53684f114c548ce009827d0626226c9194c8597ee2ed464f80f519094aae12e9013086147a6a118edca2fb2fdc1998a5894532fdc3738ca293f3478c218422f845e27e41b692ad14522ff28b6c72d0e6a1d1a7bec2ad19b21192782d14903c53b8e0bf814f114136c66d893b89c0b060486f83e49bdf257c5024db1a55a42ca512cf051e5526067028f6703e23b8a485ce05052e37ba445c90b111604dc4c086fd0dee14f24c0c68b121704d444582291302289415e80c705f204dc82f825d06a210bc058901315f6510c64e890a944b04dc09a888b144a0d446d883ff030248848aa81530a16068c89390a308aa3a7e4788899168536c64458981026a004c7be8b430b7a0bec59e8b4b22fa36c474f84a9096a1bec2fa85f10dea2ce411b8e88a2c745b43164e9f9d3e45f425a82589efb2604512824f026a08a447882fb0592478c2174a25818e09724c0c1351116018c11482e300e6260417c82bd19b2226420b9162930304d409b807100da2304039812f1116018c009825d1efa2d0c74f889905f62d2c20b92ab130217d42f8875922121bd46df91e91d112606955912713024af44fd8097144a495295ed30d11214aae9dc91a121653df60398135025e0b8c47882fb05920b347be51399d320a847b34f7d845209748f18063120240348b14a25a2722892087d41f021d3d8e03e8f7c9e0b3c147b152a79e523c0e7ae82971e054a6e39687350e721d1a671c5cd19c52ad655a828692bf12ac4af488ba536004c1eb80c711154a6e0638434a027478c5b78708911709740978071026e01b41a8843111161c227ebc4631fad336666c925c91171734206888aa01b403447840a98b9a404c05488daa52323242b44c999e563a3c0b48e5884c7)) (q (ReplayFast.packedGroup 6 0x4741cf81c7027607240e3834f085e14e405891e30c46337c16889650ace135c28a439f873e07020e4c10301fa02b40bb41c181f60174045888b045207042de844904ba112c20f81c9023a04ec20090b1075a37da224c1c101f60174045888b04ba0724200825d0452112c0e4811d027642c422488b904b2425ca0844498a720d3c00985f50be21bd46df838f166a505c87f941121aa109e1998a32838303ec2de81c11116281c07d805d011608a412e844b0192109c200c401023a05d409d4427869e13a400982290bba145c28785f50be21bd437d92ad1b7e0e3c50c89fb0c062b8c6ce41c18116222c12e844903822b040ba8426889308a402e80fb0116222c171844b069e13a4009842b0a2e143c59a85f50be21bd437d92ad182a36fc1c7900d0c3e03ac85890970ccd0e7e12780fb086905de0bb8175036103ee1a7808b002603ec2bc8ca5287a36fc9af896481f7022c114805d073e093c224853b082e14e41a7888b00260f8408e813b01f6442c26388b9224e429c1d9918d19be42c40a890a2898f0d3c2fa85f10dea4ac46df838f21622e5a07dc34f14aa118406f824301f626a2224c34f08621884058862305a20b3c4b28517101206fc0d8439f81160e7c224842504b9118698f8db120b1112e6f2866120b111264048401884e09721cfc34f1116004c2fa85f10dea1bec6df838f1d3a4d7c1f0427d866a2202054d101099e3b64230405d81160174054825d045210bc22591e28153093c054888b0bba0b8c7808c61161e2f8c2638a428387224c6b0405d80ba022c4458229073e09f445c943d07c210040e18417020a3bc2200c25d06a2004c31092f516de142c76f427d873e09741a8805d0116222c00982290bea17c437a86fb256209f41f084490c410e7e02e888b1e010176054808b111608a402e85170a2a14e42128417255a097452e8351287a0f84a0880fb873e442a02ec0a901160b8c37a86fb01f609741a8805d04fb19444cd405d85c6022c05480fb04ba0d4437d86f50be217d4274888b002608a41f084491192478c31080150a7609f402e813b01d606b207dc4e9002608a42ee824f084a106c373850f255a32144498bf9144e2c1c5b48bf10ea206dc50480fb08021ff20d6ca4318c22f8c6318ba90e9606b2373c34f0bea467a319c633085d1aae0f88cc08c4327e412e450d86462202054c6210152022c445822905c60be428682ad020a1aac2de82290a2e145431992ad085e093c3738a07145e12d445546e78b7a22aca0885bd1606304451788bb08e63de2333c5bd0cce2e82355c2291ea21bec37a85f10bea04142de80130d56281c3738633085e024c3fd84b517651fee6a48e1f13be1d8a373c5bd115612d42588bc718120c8453546ab84523d4408280eb09d240ba333c8931ac222aa310c0a90896022a286c2bd19b22262285c517101205dc286444b83ae032c17c8b6f089614ec28588b903d2079402b805b049e090c83a86208a1714e429d8b6f03ae032c2f886f50a161cdc355824f0486090467e8621882a10ba225c1d7019610d412781e51dea1674225450d8ff606c2225c435085603246d2919910110e76218839d0822102469440a98c4250f431080a90116222c11486e71172449c1f080130742199c082803f057a226446088bf2772112c0e181c10a19199e85291fd24f62e1c12092f5057a40841cf91008c4302a4045888b25621bd437d866721ca16443108f0104b9199e1f086670dcf0414808466787363c0421840a9845202a415e889905f23362054c08b111608a410e80a9287a004c1f091271172145428b84c50a76109420b825d045a199c875910b0766429c00b824d11b63ebc3738f411dd9199e1a883a1020e04b46638cbc873f2dbc16891fd03ce45ea054c2ad0116222c11485f50be21bd437d839f01520ff487290eb117a1942054c6fb0dea0ab400983e108920be408380ff025a04cc0548425193a09748568b930cce226a054c6fb0a1e21bc0548f9928f2097444788bd9b6634c2437d2ab012621bc6988ebf1f5d21be87f8473130111265b781e71d110e7e04586fb0dea17c42fa8013073e43949af85931d990e7e00985f101161bec2fa929b11160f841cf80150892143c212825d06a225940f3886e91773ddc7ba486f9156260423994128a1b143421880af24b11fee45e88bb04b91b9e7a484671e99198e32890e48abf0ae45068a2486db3f6c78442b9857229b2187c663242d03d65ad8b2d16420c8c07a422f83620c3c8514125824a0b82045c88b00261774045822f0302070c867817f21be053c06d92b1245250f4392836d05f622848938b2f124644040ef805f2292116412e855f254e299c70c886e8abf37dc59a436da1f208be0458229045e50f43ac87030ff614f498a872f0abd08be045822f111608a42ee82e3122e071c29e82fb0e461c9c3ac811d02761b9c6668db120b224b418c81a3049a0974212836d140e21ba1b6c36d21aa43fa496c1c70a7a1d6489383e48dcf04740e3853d0eb21c9439e8a5d05c2281c4968b37186630c46178bd3173e1b0c373492d940e14ac20b83e12216121c07a92a71cb212ec40e87db021e3c8207acb2d16b203d45a749178116222c0098229122e0ab401f81c705f2241429e813b003e407c3ac88a90516153c92d4917811608bc44582290bba) (q (ReplayFast.packedGroup 6 0x71c89388b90bba004c01183630e4a25cc038866316b2105c49083d723fe2d5c3958725021643ac4ca801f01ba036c22c889105ba0a4c58c80f48cc7008c15f8013035a22e4893943d00460d8c395897300e201b407f92d70052407c33191010a2a116452e86a718c525ce09f92d70c5f071c20b862e86c7008c0d6943d038e449c45c9105082e0d8c4b9807116b3004c5ac8b57827a06a40d5811d0ef24194149929916ad2d66085851501ba4fdc1498b57812e1a9c5a54973827e4b5c3174363a20a105c0d6943d038e008c89388b900260afc1b192d7020e03fc28a862f00da198e0ab8729015a0972317c62f028106b62fa802322121d644b985f10a0a105c1fa86f509d2198c009822916ae03ac083943f115245340368c0704ba0b7c5b18f9103592d5617b82ef133925ce1ee8ed08cc72d542f88759082e442428283f50dea008c2fa801304522d5c14992d721622d6406e825d02160d4416f80710cc63464800897296ab2d542f88417221214141fa8023002608a45ab92d716b23e445a14b5981be42b4085807107292d5e889813f00e222a25aad1090dea008c2fa85f10eb2004c42d825d05bf04746df8e8904860b7a012c0230bea17c40098dbf04524e9400a825d1136078401282de969f3ca49a28e94852f0a5ca084023941a008c02e92d711c22484581402380462d168c7805c922f245c5a540238046283402e858122c240fc01d8b2d838e2ca68c990cd1643337c17d402384ba0be402e8023141a08a42c085f7224e2c848d9904f0342068c15691d716052c8617c8581207e1c0e008803d27ad008e5068759045201742c09161207e0af40088b2100461c0c8a28edf04ba09340cd853c964301741ed8b2100ba16048b08a0d0dea40fc01d800d0eb20be49218e8128212c8602e858122c240fc01d8229164243348704b23a0063d5422f8e9a9643283402e83db0b02458415e850527721bd481f803b001a1d6417c92431d0222ac84091251d95283621a805d141a50241e884310e120972506ca0d04b92c1e25984a918d128361a885f10452004c02e843107a218843118709160e208c5908ccd23fe017496b88f1030214945068f5696431884490858125ae3b7c15e90cd21c2497482a903f001e0fea583c58125ae25941688b0705f529b6536843484d72dbc384826a963b117c23b8fc0960f075c06586f50df6259428c8f450e8e1a8a581c1c702752bb60e3923095c70f449004ac189e631d2477c01307a223bc2184a7393f2406c0304a6d87a235624a5c94b05f5111e6c384471f61299e183841494c70d34141465f8b36197a52ccc2f0b5230c2224c75908aa112251bd2fd27d528a651483c9078a3f52514ce271c660ee470e442188420bea513c30d1afd230e46191fe824b0a04092486d8de21bdc4364a11a4d600a2506ca63168528266e98a7309f213f465c49f980263b8c87949f3889e2262359c74d0d65277e5198c1509e630624cdc1df05f524e67858938932b42c43988eb9021502a63b980a892f705fc86f8b3e92c7318c82e8c5a8dcf1bc437b867f0dcd257e58e8b29064227ca193cb2d17220c9c513494b9b7e1baa232c341012e19842324125a53204924a3c1a3033605e2496c5a71295244e96c8e7e85fb0b2c166822f845e159c0d842c992260b245c582fd065e244a48bd3891ced0a5e4c0829712163b3c0f88f068ab33ca43528f308443105c11040978ab2495404b8d0884d72e1c0f1904d00ae1052087ce591e4200d472c8f21021e1f7c3bd809504d63d8a2acc0970ab24952477c8db082908061008ff891b702ac47748bd9656288c1938b8c91770c7450840238e4e008a447cafb12c1109e2138bd090471c94411488b84ba090c375c6eb05f521be7ed8edc81934f6495b405d80ba15fc8fb801301921a1c34485f1117a01742bf80c90d12196432a86870be221bc1da85bd1116004c21a824f05f6472c74e849b0ff7387c39ec95f15c618ce25a84a71955032643783b50b7a017445d857f23ee222c11482b303020324503873d0c66498452e8c111d5a44c2064c05d056621bc44582e3076a16f43338a07117606042bf866904520324341875d1f9a432c3018a2f19ce465c4bd40c9876a16f433388bb0afe004c2f886f10cfe1bdc3fd80150192031404988c90e8e387c4af8ded1d5921be02e857f23ee004c43786870d1217c445e805d10de1a1c2f880130afe1a2432c868723ee0b8c17d888f20b2281477548bd8caa15fc17d91cb023a0b84121825d083e4daa447c6550afe0bec8e5811d05c2090c12e841b26d521be02e888f10dd22ee37e868a8c67004c11486fd0de219fc37b8015262a1464319488f8d16220637e910890df0174159888b11021a2c2de857f002617c4378867f0dee1fec00a80c9012614648e5886f140a22aa440c05d0d160acc44580130de219fc37b80152486194446483e090df15fc00986fd0cfe1bdc3fd91a50856060400a824f0e6e1ff61d28fba8ff7004c11486f10cfe1bdc31086e78a320052333cd311a920f141e18cd28a170f141e18e00898f28f42548a36889733f44ca4449a536127a0d7c353035e3dbc26888d688034ac4218439f82ee04ea0e4c1c11e6e3d3c2338f5c83833ebc07dc45b08e63d52045cefd1e410176045805d05f5022e0e0824f01f60d3c045888b0452) (ReplayFast.packedGroup 6 0x346c4914ac5a0b242642a24a3d80261614601479d825a2fd22afcac509522b2a0fecae71ead043e3ce855f03fa043a1b5cc1f1612459c5e88c1d1466182c17b836a88cf119c7ca4567810a159c2eb8d12884f109c59a43ed80fa0fb251dca6f147a16a451d4a7f80de2d1252ccb3f04550aee22982ba85ff0bfc52c433d867a29fa606ca210dd530265e98b7305da30c20e8c1d100be00a2603c2fb16de2a4a431cc15189a318462d886318c530061128df297fb2b5c56c8acf15b616fc55841f383e63c625fcc06f0855119e7d584671f3d2a4e03780932431056e2a5815a94eb2a4c53a4bf5807e22a25f9c08515f60c2c6db483382ba0dfa371c24d01261b8c4194a21810a0c2c73690a293bb4e9c510434393ba0d0a3b7cf210ede37ca53fc333155d27b654f90e914ed0cf6198833d14411dbe018876f2475069e2de885b034d0d0e1a18a7e8b3333e42cc83b713d92ed65da8c4497e346f42d6926e97b751b4796408789aa021a5e4ca071ed92f1e7b68a331fb230625e1cdf507923cea5e0d0c3066214925dfd185049a478c9bf4325864a0caa5ddc41f14aa0eaa16fc2df22d628fa5dbc5a725f928fe8d78bda85bf2ed451f82de976b16b42d48c4297533f1470a81f11ee12e6e009935921c21b5445c8568972f0894732436b836a0daa5c8c97524823dea5c5c58117e52e0e07b92a91e8503de1de83c901ee38a25afc7330e01069e59e81a71f4928fe2d58c4493e328fc5af4343868627c25b4c66f2445298e5318d188b931724948475f9ea61d7c6fd4b5d802a15025a6c1050a2d231600a85fc819f033c582488ba3222d7491f46e780da241227dc4fb138d188622d8e9289ef16c42cf83e0848f43341ff4183968e2d0c27b8b4c8047091c6bd4015802a008c322857f0452017412e868b25ae40fc37886f70076464c0c186e7118a09320c1c25d06a247dc0c1888b071d11ae7e38fbd08d63a8a011c0150c8a008a012c19b0352331c09e40158c8a009411480150d161b9c44086208c87160496b903f00e204fa31fc1a3241907ce0f98dfe8c6f0f7c09f4329837e040c1944025804a2da432185f30c6e18fc2ff8ec896d300942bf822919da220434486f704ba0d4432b82430c410096322802494bf12cc2548a5e96b30cbc5d540d188be03425abd21505011b9e0e886e69633414471e4aad810a353a542c06f23491ff61eb91aa867f0cfc556461f8c3e1ff2518c5d921dd092e2e9824a85a704d4169495d8e4a3ac247fc51f12b9062e18e818a841723fc1054533896614ca507c4b71db5283634c910093fb0a04978829293cf279c7048edc93cf27f479549e5917e05fa192c33d13a60c94507433f86620c9419f8b9a861f0374978830f050527469218876932b282c4f3421f843e3c3224cc499036125ce218870904b52486179838e90ef43341f092311d891e765438a811516498c4e8422f8c4602c4117432b93a62c6c1958a808deb0244542424b84964cca332cce31ee6510a317ca311685119607e810307ca0e748e380ad0b9e4cca1cec3e525e204744b5401584be008c01293b300290096011802484f301b4460402584f222e400a802522864b5c0099143020608a41ce812b00da1f7412e439da29a18bc67088a8804b005413c9143020606fc0098025065305fc45f806d2189009611492d701fa040c0df825d06a202b4a1e892900490b7e65b916b18190a7e5a68b2b06462c7a140c28105be0a7c74742df853a0a6c74d42819e1a3c7c1508e8c84f3008c00a92b104ba483c2fa85f100260a048a182df073a09e442d42df837e047c84e806d0fb90b76038806d00510a060099143242a09e68c0811d1706014c3ee40f58e4a4a6a012d0c505b9005607a8a0d002a0a042188293004a1d7445c82bf002608a412e91e306a2188c13c82df0f3a346216fc2930eba22e46b78581201a145c15f846528463caa140c0f5141a005415f8025169650f4506832884f3259c83d91fc804b097400a80f5141a04fc03680710bea17c415f83510452009414984310c46478c43b89e5217a04f44b2819721c242cc82a903f1fb640348408f2a804b08a4506813f0bea17c415f8025124237345a1402586a2004c37d86f505be3a043104015a5ae097401280f5141a25cc114801504f2145c8d086611fb63e441a08f84802b25cc00a802501ea283400985f10bea36fc1a7866323023b841408665048603747c88965021601c4862905b06d925ce0128fdc8d4f080c1f24015804a03d400a8a0d224e50f4978829316960ca641486a6802b03d4506802510b608a400990b106524bc400a8293227a0e762928f168653155c0f4862084f350f428b8329284629747c2402584ba03d450682b7073a09e406e8013004a160401e889b015a25cc45c875d0bee08a46b7861c804b00941ce49738bea005444d81e104522e4a012c0f5141a0adc13a8025287a145c194942314ba3caa331c5f10bea39bc00a439d84ba198c07a8a0d073a449c28b81cf23423f6c78c439d86a2198c07a8a0d056e004c2f885f5073a08a466c8f17200225a42a8913f18c6316c9708c5e8cc709744b692d701ea28341ce91270a2e073c22c82030cc10e761a892d7056e03748a2822919b2116437d921f12c2188c218436383764cda16ec013073a0f820d6c3e1082e0eca07ac1ad287a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29606280850836109404481c500de48c486680d5115e02942a585550aae44bc81f8ded001e0fe42468fdb0a1e33c40fe40d5810a03140e282e30112109404982f904ae48c403780d901aa21da06cc06f152617f428b8b9115ce1b8a06acb8b1721022604281c5011206846498093011243340d182f9010a07141e892d722c2152c12781e505a608aa044c09305f202140e2806f018a201c0d88119023604b412781e301aa036420f93e70706002c48f82bd08a6022206cc08505c6071403780d927ce0e0c1c082bd0a96114c75d8b83021d036650290fe81ab109420d80d50b06345481f800f12be12348288e690455035620d842500de0af422980d50b0208a4542903f1736003c38189611cd2449c37d848d10dd035622980af8456414406a408981120daa049c085038a024c0d18ce92199024e0e280c5164102265c18f4e810b031c03780850b7a031404280af0112107c0e181c5025a06c406c82e300de024c5668a0702160be464b816505ce43fc18a8225260617f44a28c9d08aa070435c431597e20c9425a8ab315d6276c18a8ade864b2aec57e89e315ca0c560da88b284ab48d407392a482cb2b3403783a323f608946d49303225e0eaa085c10b21620d0c0078c9d0eb2057c3668dc11bed024e0e2812d0362051407582e304aa0be464b816505ce43fca088a9f14ee05740498759154e504c07d8c1485cf2dbc8fe80e7246905960378c1502ca435426382e7066e157a0b2c06f1cc243fc4578eef1e522fc456589d715922abc0b28a3684ab01bc0e281b1028a0b8c17d8255062a295484c8214862b305486a84c705ce0cdc19e8a8285cf06d41aa87cf0f2605c423691671f69095603790ff115e3bbc5f88a8313ae0cf47e241c3838a48c40428089083e04ec86380af1bee071409d811d05f648c408c90cd182a40441578d1513da3c9c794845f1d1d022606281c5015e02141d4812d03620b8c037825503860be490090590d4242c484c86eb152e22bc26e87230eba022418a8a07151e2aac4e689d306560c942d6853313a9022637588af05c6022418a8975153e259479682ff0bf60ae20e1c12d01d60b8c0e282fb192e070c1738da916de142ca0942e79c3e2dbc87f41c380de0fd40e18c1510aa0b9a0e1c93513ce070c287815d17410fd60378a751dde22bc87f425585c609521d4c2e3038a48c412ac2550e7a0e8e4e490fe84ab01bc502810f85be3d62044c93504a9021605781c500de109420d810f07aa3b5c1d19437018a0224096810701fe06c45fe8975115e0214469408984ae01bca1d83fd286e0714918813b219a37b42f6803f120a0ea4044820f091a143c7ed89951e550ea608c82570f3a2a4c5c983f50a2e48221d1c0af021e106c21280c500de0714594812d0e6206c400783a3115e3b5c1fe943b181a477c10c87250e5a0574380850f1fb60d0c79543a380de3b5c512410f8836109405781c500de0f8408782f916de031412b83a3025a06c41d485fd1dfe2a4c2a68085145e08621d4c0ff020e095c116801b07c20be45b783a9010a00a41d08b9110ef2b9c87f43a985661614156825707c20be45b782e3246625d46038b4d0dc6339ca0843a384ae08b400d83e1246204ec8668877007e046408d85570b2e00a46f683a286db12341b6410f8836109405783a9018a043a517c15d12bd043e0e28731001e04b40d880d921620f841da82e300de02d451785fd225e251473483b314aa4264249930d08aa17ec6c584d1021e0c9415c8f2d0ab2318a517c1c5025a06c485883e100de28944578a2105f64c7c91583b2944b01bc3fdc97517f90ea60e2841b246204ec8c98877023204742ab82871bda056c74f43a3a432022406ac48d12bd02be063806f074603542de82f900ba0b8c0e2824f018a1fec156812d0566041c07f8013045606c40428029015e0ea438391671ebe3cb41738be318ca0cec52143a9883e14e41d481e5209a16742b343a99c9e28941d48a3d0a2a05745148a07145e297425a8d9494530b24a084a2587564dfc2cd8566815f2fe473c826b015e2db4512870708b247a2512c4e90a1e2f240ae8bb3203a300c784485594762ed49318a3e8ff701bc02e80d50746071412782e3246204ec01f801304561de404487fb083e431c976836a8ff707145fa40d5874601bc2de87fb083e01bc02e9419144a42c409681c5049e0e8c10e80b5045603148288731036200ac17d8ac5075a0dac5668a071c3e38c451485c301aa1dec4148855251d2cfe213941090c7116443147fb944a42c409681c5049e0e8c037805d018a06c411582fb158a0dac3fd83b1170e1554915830b167d28960e28b2893bb248ca08495f8a1e21ba491c95f1177277419988ba8747248c17c841b084a01cc037805d05c6071412780c5002608ac8288bf501b204b41598107036202140148a2507c20e8c1d08b6c944b411c1ea8e4e8747004c1f08f05282216141d18a250a1e05748408bb3203a300e25990fe96db42b4875815d16d92fd6918813b219a04645fa84531a2a0af25fac48d0a1e3f6c79c8f089687004c4824923883610940628922944b348c22c836c924701cc0e2824f00de017417d811d19be04ec06d90b10e62003c562892307c20ff4a1d91df21d608ac10d8d1b02ba143c7ed8459144a2d0a491c11d170e0ecc2ab859b2456) (ReplayFast.packedGroup 6 0x1c413c4101808210d2030c649243619242fd804122a608ac2db859300c2097411e820502020426846822b06fe1002080d35f0b6e50ec00980fb0bda042408090270ab5100612e8709080117ee32485bd0b23010400a4061830217ec4708947230e15f43248013256216dc891935f0b22164c4b2822b24360dfc01f841500c222fc96884308bf706948bb45ef8df21bcc32885b68bdb1be4379865724ad16ae98d89f28b0f147c28e8c668b03491488086c70dfd157e0d486008aa7236c25388b68a6701042a044c7a8d21ab43548f668957439c22c44a78e6a2f3420a4433a3c610ca17ec2fd1569117e22f84750c41117e79a845f1d2112363ab857b0de217bc31a8d5f24ad028629480a088cb0f5c8c2442d8a7a1d6c2174387870e43ca215c42d0855114e020825e87eb2edc4ab43a9a26e07d21d2c09d217623d43be43a38b9a51fa0d3c1a7071d0e861ea85bc86db00d42c391b686d72c145f0862917c90cf68158f931f3a116c7d1432ba06202f2194c13f038e1852192c52728b90c561c782cd13ed0b9e5a584a717090b4e6f78a05095618ca10bc1d30ef2086410b80ad12d501d6008801900e9094e02780b283fb0e9425041d1878a07420f5c6450869079600a8b4483a30edc71741c585a207920e1c64500b907062d58cba834f175c10b41658e264d5a08cc2cb144206c2087c6931225028e5008aba8143428c17040899f923f0c1e48e16810b094c55e40738926166c32e86a28083031c0208d250082032c0eb808500e6041439c834d069e480c3754073808206941ff808480d7228409e404180de01042de8041010a01bc03587b701f501ae02083d500e602140e2806b008a1edc0628089073e27e405a8a728113021409688e080d701041ed842500e602140e2806f0026031403590f3065205fc86f805d28760b4a035c073010a1edc02081c500de13a41cf8119023e0474470812d07fa216c87389fd1f223a1a020c0c70112059472a808502ca041404481c50082028406280a300d642740ad83b08147021408180fd020a071409681c312d606c4969814f02a60744922808512d607140d880a3029e0224343825714aa1bac5df8d8b23890286020808502ca071405082e7010a03f40818105038a04b40e1896b036227e453980a3016b266c12b40a380de01748f082d2814302140d180a1014642d2020c08502ca041404481c500de07ac020902500d6050484e83b1218e155c20f89fd034d0106044808502ca040c07e81eb018a071409681c3036207040428105020603f409681c3038a06c40a7815313f201040e8896b016a07f4087931f21662952087c8d7021d07060428153025a03144b582e3020a01bc02e82d30aaa15748808bbb038107ae0428165038a03140f582e7a04a4314022824f1d5237aa0f5c089010a040c07e81c5025a070c0d889f914e607ac2b581fd810a041417d41eb825a02140e28a7302a625ac082806f049e017411582d3060e4a0c2aa855d082a07948808de510c5043e22c89cd140e043a0e1d05302ed022604281fd038a070c0449161204a4314022854b049e07ac6f54089810a070c812806b011107f60e18085038a23da0e1c08502ca03f4081812d020a10940e281c307a24b5c8b0915f0a9a153c2a988a512d606c40bb839d02a629cc22a91fd05a62ddc4ba8ae703fa4a9c31742d3849e29620e1c08502ca03f4081812d084a07141f081c3018a06c40bb814f13f207441d08085025a25ac082806f05f6095c43b82d31b1617f44a2846523190b4e5168bc12821070e04280fd025a041417181c500de01741278b87018a25ac0d8817705f6054c6f290ad03821a1c96991c50dd5070622c8707129e3c220b2caf70109043e22c89cd0edd02be399834d0e5602bc695410b8232350206cc7130d61035616c91832335021606a91f90109035606380d500de16f403781c5010a06ac06a924302824924085805d0e720f548ff80d88217325c07dc15b212903669218d311a9201bc399834d0e560ff48758d2b01f61c0452e40d5818e02140d581c50282490c06a8a7f1caa06ac06c8c970215036633380cb03ae1ccc1a6872b021d035606c81c5010a06ac0a0834f00de10941e8805d01aa325c17d40d58196075c6a48733069a1cac06a40d9810a490c06c8e55038a02140d5814101b229fc92180cb03ae1ccc1a6872b0cce042c159810f8e0228a2085c6670196075c1a689dc81b3021492180cb03ae3524399834d0e5610941f092d722be0356a0880af8e02339a042c0c70109029636680938eb21c02042c085008a01bc04985bd038a02140358141023a093c0f18dea81270214212841b01260f6c05281c5049e04fc08382230282047484e90c500de50dc1fe8ded1ed602bc114943d114e259406488a8815f08ac828848d1fb6143c5b18f18814b07140a0811d04464274862813f00de1cc400783fd2876216c8ef8ded07f23e441b6409388361094042806b044607140a0811d213a431409f80930c864584127854f03c637b4057409380d607140a0811d0113422c6f54085810a15f4063808501120714649811f03520e042a78ded0a964bd4005875e811302141e8841b084a022403780c50126029496b80d5115e1fea06ac1c5025a00f412b91610aa6153c0d882f905c601bc1698e4f243203640ab87352635)) (q (ReplayFast.packedGroup 6 0xe5c2268643068e0c845d980cf01760b8c17c8b610d2602fc5f08521013e25e4892874b0c1243d4824885d0d8a21d45f38e7f047251aa04fc44d0c860c8402089a7017e2f841cb80bb05f22d8417181b31766265412886930082269c5828fdf229e1ecc3da87c10f0a0b0c180809f0e9a2fa4211919517a102fe0c8844d0c860c845d9841d017d06461cb844d0c860c8405d82f916c20b8c0678041134e2ecc30a8a4f12f244943a58191160a0d44058862307c62f442b0806717d21d640e3823921022a9c5f384b509e6204c9748be510f64a943e291f0832301043d889a68177033c2268643064201044d381b31766185452780bb0e0e13a40c889790e96449420081cf160a182c950903d06d62f42200c44d0c860c840c8912500822ecc4bc874b019e185452780bb0e0e13a44d381b317c2295c6798bd117d218a404943e3889a190c1908bb3082e02fa1b5c41717d1073e1b58191224a033c30a8a4f017604241cb82bf056e42048b083e320fe073c5b1925d07fa119a1f1c0cf087a26521b5c191019e185452780bb021201041cb89950a9e073c8578303887a09720c8c99504a2113432183210c2a293c05d80cf1e8e0c0c2118bd10082269c0338bb30b5a420425a81c70d921d5c4668995072e25c40848013083a0dac946810b023e112205dc0cf089a190c5d98615149e19a484083e308020c0c1908041134e06cc211930f04722f4486a8be517ce1a4421c84f3111a20944138815101a1e0c9f0848f090a12040c88167077602ea200c3e30c2a293c8408669019e11343218321176625e43a58401261e08e45f28be70c6613cc4468609104a2f8443a84170dde2f42200c9790cd2113432183210082269c5d991250c5d0f8e1f1844d0c860c845d98b610c2a293c1cb90810cfe1a04067801316c60c0c0e3842304722f445f384b50b5a13cc4098be5023e042c7d2935d08910c0e226864306420c0a1f1c44d0c860c845d98b610d261854527839721021a0433480cf132a25e41f18bd1224a1d2c1a38e4717d208e420b8be717c21474362894087c71d2c3498041134e0d1c00985a7141e12d45f486af047221ec43c887517ce205c3f6885f0a3a1b1427987990226132c8b88843086e2f941f18b050c0610041a89000819f004c4ca8615149e0e5c2268643064217cc4bc86fb17661d2c3338041134e17c42fa85dd178a460433181d7019d199e4ca8615149e113432183210be6010400a897917a22ecc2ee8b610d262d8c333892c8c872ecc5c6804113461b8c4bc87530c2a293c4ca8643173a00543898b610d260bb44ab87cb10ea1c8496486b1174e19a420b870722f24072390c6e322411c4e3719125171a0bdc3218b9d171a01044d186e312f211340da92c9174e105c4b3901d25c22eaa321cb8d0082268c371864312f11c0e3a782f71dd11b8e5c6899517661d3c02089a3089a06d41288b0105ee0d7404d87cf11a21e1403391ad173a05b421186e28dff05ac4a146fb932a093e127805c8c670d1c2798632889b113435cc041130518ce362851d108d113651186b912f22ecc2268a490c66185452786fb0472291c28e8a130d8a1bfc5b08345072e0be498788ff14891bfe3a9834505da1a4c91c89568df7288c35c89791766113452486330372177417b89e08d731ae452646e39126407235cc995144606e41cb874f04a227a404d82f711a20d7403387cf0f8e28cc84390a10832108c520901d2626489c8a784ad16c2075c9858a448c6718245208633082e28cc333c4b52101190e313912505ee255c3e587a30c6b019c0fb46338e321d4c313912505ee1adc9458956889b2ecc0208627037a18545278995224a0bdc2df92e1195a224c5208a45146613a400a91c523e90e5e45e839714260c744fa439786420ccc58f4303976602fe05f8632824f1d3409340bfa03a1d3403789a70c2a293c4ca85f3144606dc5c68251160a026c05f8be108322f44093c4b700ce340205fc09b0e9a06dc30880bf02da08ac0938396817f184404d874d068e146c05f948b0efa1e0c18187f910721c8441a86e50d1e0e2c8ff844c8c6701043198669224a25e480e890d1222185452789951416269c21a80150e0e13a481e91570c0a181c2b9906f0cd64202319d12512f201044d3862fa03a51ac97f462997c202744bc86090c2a293c3658be70e661cbc39186bb0e5a1d2c51181b3171a051c38384e9210218a4349869116c22f94094920120b224040548b028c5314741a390e3108a04343f69341111a10dc24f8be48c4301044d346158c2a4e6c5114615867650a224dcfe9093518060b389d88bfb0be487b45fb899a0dfa1e3c3c71c9638941e18e42878f17ec1e283c7201517ee7f583c91fc917b617d92250b4742cc98f45798e4a1baa2adc40907c11006364919c87430a6412e403d807a093e2c8918e818b226c9c8403d807a03142c1903f0076091a062d15f0079018632d82b1073900f603092b126c21c1c1158d1f0802458472a803d0a96153490e83d1018a156c2bc85a30436093c1d045a3802e081484b812d1bd515e600982090ef1031601e92b10d1a0314444921301ba23ba2adc70702ee40845af4401928e1c1c1158d1f02124d84958804107fe29b43ab82510acd0e8638485a282131c94a4d4061808201842bc86490af60e840844279837e) (ReplayFast.packedGroup 6 0x376478b40598a0e23fc02c88f691ff03f40818041002606fc096839f11b6395446b842f0c92387c5e848f7837e004c09680fd020605d40bb88db11eb012c1d648efa15a464c3fa4699837e1a6402cc11f002606fc9ff839f01fa040c0ba805911b621dc1d785572201235e5f18bed096a2f4234cc11f093a128434c819091a7105c1ea83d713a1082e5e2906704163a0a1a6c1b90699232619a908886df047c24e836f08290ce608f81c70812103412a81b0846708cc198833916b508ce5778335150d03ee07d875704651136009844c9077195c34443c19d7a0f04759446390763a6c2318de68d4740dc2f445638c8a10bc11485628a5f395c73281ef1ca50c1e8aa8e97060e15542eb86a3071d039e732852f1e5902be05780e6859f02bc16748c7815e350a460c0af24590bf605782fc862702bc189444d815e113245ec0af1a4122ce0578aa8814302bc05045ef815e17ba24dc0af093522be0578e0c862b02bc18a42c3815e0b0a192c0af064922a605788c6914f02bc5f948a5815e28821cfc0af073d172605785c8845f02bc1174665815e199244ec0af124106be05781ae815302bc0544177815e05da447c0af111d112e057844a910b02bc83b460b815e182a43bc0af24e90bce05782f2892f02bc24b46d9815e1b62437c0af19d521b60578ebe90c702bc85141ed815e07b22c5c0af0b1521560578afa8ba302bc2e84747815e1d1a424c0af1f99211e0578f6e908b02bc7c34843815e3aea418c0af1b8120b60578e80904f02bc7544825815e357a40bc0af1ac9204e0578c8680b702bc02d4079815e01e2025c0af0095202e05788c88c4b02bc312417b815e05ea403c0af13511ff605789608ff702bc49447f5815e235a3efc0af11091dce05787728caf02bc32b4763815e1d8a39fc0af0e7d1ede0578cf48e6302bc39847b5815e201a394c0af0e51194605786508c9f02bc3274527815e149a028c0af00a10e3e057838e836302bc0d84243848620b2353c3dd008918e691e93e28b1f0ac43fa421b815e2aa410d430b801e2122156ca1f13b2021683c8084833b42bc5b141198082405205fc0af055a037405f8133033a0b2c08c86a70f6a18e41fe943b07ca0c34185838f0362104c2c74639815e18e4513864e8d4f0ab406e80bf0266067408c80410c8e0ff4353825c833b0ab417d4119815e0b2c08c8aa922a208f40ce864728751ed60578203047e35fa3d9c1b3036a18823d5c67f0d0215a23ccc0af037e34ea3c4c1c7209513ae5438a8b09f213ac4ec902d15111dbe2048d4c8ebb10ac26e841487a700ec1e94745a506299a39ecb2b16922d046dc89968e7311cc23a8e9a8e6706fc460472b844a42da221c0af08851c0e59787f486130c24359c6b3077e0edc70846b39f5a0f1470946ab80be202a263c5750f5607321a8c57506f108ce0578232853701047f9428f851e0a6c745434d8b5a1c0a0d5d20515a1069e26391ed1e2d050e1ef8142833b02bc12581a6819701041f18434815f032c05783830699032e1a6803b19821cac6aa81f1019502be1a683dd035606741a891f90082349409d825d002a457c05788308c5f1a4c35945ff9f3612621a6c34d0e5647e40e185fe869b47e43958d55069a1aac065434d843a1cac698834d06a234dc66d803504564a0c06391531a92189c6aa83c306f21f646ad8d3d109e18ba395c3510082491a22ac6f30df214620c3c753030d01ee03d84548a8f08942a3472183721a4c381471386a62262073c0411dee039c39f46fb836a4a222a3c6df0ae6151a377c14d09b6515481146e3818e0ed477b84468d8b287450d469d818e417c3fe43d380aa0f4c83142cf859e3aa2333cdd71802380a170cbcd05c1148e3a5889c85530aac15482e323e50d3e1a786a10a45036638580d88cc71d5c7cb4643a23640fc0078011236118ce06e87f507ca2c6446d839c8c0714e437c851689bb18ec21a41a5834a13720e9c7350c05071600981c4818b074c062462f8aea41b21cec10507390bce39182f2892f066424b40d1877e03422f8c7590be102fe39a80be89330f5c24c455f8e6a157a0fec69d03f9015e055908e8047015c011462981ca2ab21b1c1bd00820d8a30ad0851731049600981248bcf15d42f3460b83a649ca26ec19709b9180e39c895c8bf3004c4f242f38e5e0bca24bc1a9092d05560098154853f27c414f45f5974648022f8c6cb276d177636090888133171404c446388c6378a24fc04103d50ebe24f849d0b360eba2b7c56f0e9a1d3c5ec456f988a1d545ee4511953a508a279c4f30ea61d2463f44f397d61d145f744cb8d1a08aa079c57f002a17e2004c3790fbe1e2c1b6800901e5126620492ce891f031c00a448d9fde38dc1e08ffa89034cb43c484150e5a4f4a057cd49020a395421180ae88cf010412e445fa4fe097a22ac0350a2111362bf848d10d91126020842e88032ddc0bc43e3837e0e5e88c833f837e004c1ff922105ba4332196c33f065a2ccc546831f164d0cb636d8a7d065a0ce458d436b88be51ca1a3c21d08a50c866108bd1066a2cd2189c01300a222d2187c04104460204129430182a20c3c18942fd89320e3a161c56f05f9073e2e68d52838b0564870419180821154227910100ea48c2067c72d0e4a14640e240bf8e4a0b3453140bba13643d204fc615149e))) (q (q (ReplayFast.packedGroup 6 0x105c62f43178a42313203dc3b51ac600d49ce80031b7a0d443ea8761062e365c1ea8dbb00f636d218bc3b524e20b0c6dd83df199d01ee239807a860f11cc9e3400180020e4a03dc51f0a3601ea180c51d0a364dd2001c0030a650a761f487ef257501fe838927080f70f0c25c8368800733746b18041002a01ec8c782290a3e146c6998d1d1a5a15dc322805d1a96349c239829d0d52000c67784bd1032206c3f0880110ce01fc9cb867b1a7e351432692948007147c28d8167097a207c001407b802a358c8c78d5100f611bc23c8d8480f708a410e807b1a5a05b466e407b860235c46728d690aee01ea180c51d0a361b84281882f0fb633741a58d3285cf147428d8c7085cb148428d8c528587148428f804707760e4a13ec41b002909e62b08ab684ab1fe441084070e2a1322119c71d0e2209541198bea84ab14845f0851b083a2fa2119c2330a422f8428d841f17d108ce2908be10a362fa420b8bd10312064c8e489a684373a3c58e846a83db054c0df811f0f6a112c208848083bf32fc22741c38fea2214209842f0c324fcc9918450833f45d49ff4179801a005c373411192ae4cec686405980b206fc0888105072d044e0dc9004822301640df8397037e0444020805908464ac4462822b01fa040c089817504ba03de00980ad040a03da089c103256206fc86f85f9053e016403681bf02fe4314813901b0082108c12e82fb03be050ca08411180820c5c02c40f9825a04ac022406b80d604149588686815f09e49ff406b87c6016695881bf008201640898135015e03e403582f900ea114c3ad863b0ffa0af493e8f9b128e100487b845e80d703e402c8113026a01ac2838111256201040bc875b0c7601d440387df0d0e3a7a0bcc0af08a503e602c8113026a1f5a057c1130222070c020822b03da081c12e811100b2044c09a806b037e141c0f6855d03224ac402080af0456081c93e88990ba605e4006812f083a1d6c1d78567060e067c16680f883db06fc02c822b022604d48aa812f043609442de8041037e0164035822b022604bc09a9155043608ec11f8507128e01d417184e902224ac40f68925046619a41b58c5d18ca2f8c58b904084670164089813500d606fc958811122aa251c115812f043608fc11d81ed05f20af429c888e83db004c34385850a721082057c1130222070c0358059008206fc39f8ef720c6013c089813522aa04bc28392b104560dfc0c580af033e49f42dd821a833f0be411582bd0c52094422440af837e0164089812f026a010403591551dee418c027873f0456141c1bf818b04aa02bc08892b10d0e2264224875b0c760b0c07ccf3311e22d2c5a984af01f1062e3848744822701640df81130352013c09e810320c5044e0df805900d6044c05590fc82373a9c1de8eae8227004c0068017023605dc697406b822201640df8041002614f4a46842d0e4a1c9c0c5806b001a005c02a80531a5e48d4089907f020a216c19e81ec80d701640df8041085a062c035819f0157004c081812b0f3101ae0df80130352013c055806a83db316c60a8be318c631844de84af07e9062e02c8135030104468f58059837e01640c581111caa501486683870a96210a088c0592562044487c8687091a0164a4685bc822306fc02c853d0e460104216818b0812462495890f9022230845e8832118324cac60a84f12081062e02c90f300b248d40df8041085a14f43938723291a004c07e810311b61054089915b06fe409c332822b04bd044e081801301fa236c20a81bf215a1bbc02b80f78ef206c202cc5070d32141c0df88ef03da062c13e815101ee0164089945f03a30b9c1e181d080b306fc28388ef03da062c13e815101ee01649588013020a040c3438323204a22d417283011b223e3c10482328647040c07e8105037e141c47781ed031609f40a880f725620104009812d073e236c21786490d0e1232173c2e7077e0ef471042e795d23f4213ec18b03da4ac412381051caa0b9c47b827c85cf091c72a8105031607b428392b1037e0504812811b0a721b6433e82e585ca12d4173427d853e1aca07bc38307024f9c92f800b0a96210c07b8ff1077e38ea0c5c18b03da016428384e9256201041849331022209f42548c3d136a2ce461a81b9066a177213ecb4b188226e4625833503721d241ac91a70cf1062e02c850709d24ac40208c33185226cc61581b90d8230c40c58b9f04fa30243eb81052662232459b427d98663314088933104fa2cda0c5cc31256230cc2838c2b0d82016402089b3037213a4191818b198a0444998908883174ac4619850718561b0402c8041136606e43a48b7303162cdc184c105048d07b612381ed0082041479941eda56206fc123810502ea3954184884303da4564246d32b078d0c261238e552562387c3248309117244d2184c2471caa0c242468013037e040c45a90251bb638c411281052562010414f830104122b4a246ce551c3e040c07e81bf0082004c096839f11b64a72089d3ff023614e428392b10fae1b6202cc507256206fc46b8059027e50149ff90cd05c623bc08e81130d2e0e0492f800b0a96210c2464697a562141c46b8059280a04fc17193ff023a044c0df88ef219a1a5c44c8be28d2f3e6c31c88431c3d044e5e98bd517be2f5c5b281130d2e2044438935717b9016646b810500b2) (ReplayFast.packedGroup 6 0xacc083836f10ee0e9c0ab427d80264a948688687074e1cb40838e5c847303ac00186690e2e063c0c487110a3e473462d93f918de183c5ac87948193105c28e8c5d183231cc041c4b51a950186041827d00c2102420e8417000619a438e871b0e22147c91a8c5b182e31ac63685a7096a30e47fe406184fa032403080eb00060bf415983390472433c9fb837d074617fc1ca43a381d6032413e83390472433c03093f706fa020c91a437d800619a438b8521031e0624388851f19062944645812917710ce6290851d06fe25d41158ae085fb09f404182fd00050c6e02c90b085fb4424343427d8a3609f42908c5284fb102420680d106e2000c13e924509b60fc428d89530826000c8ff872901ea15ec2ad8df7183509f620492a50825032600185cd060a15fc064865921d6491426c801301ea17248ff40c980061734182808301920bf420c827d07450c162bf86f70c8217da17ec0030106032420582fd082617342bf837d0de209c60098746819317342bf80c904e10bf62e680030afe107420f93fd0746004c3ac86f1104a15a428c85628107000c94b80830816102417e8417083a0c146ae86fd0b9a4ff2182cd4b01a214e4001833908b60c146cb8505064622bc6dd42fd8a3e146c63480830812000c94b92a4810703ac0308003252e0bf4952808285fb020c269808705ca14ec29c831b28c24e8c17e431b8006021c82884d3063619a438b8521031e062438885070a0a31345208ba718b204a619787948107148428f8c4e80c3000c28f851b03aa40a432d82b125c6020c03092970c66003c09483bb0812105c9128c688777021c1fc9051236504a600192970a42147c0949059184904a600192970a3a147c28d840d0812489461a8c3709aa14ec66f4061800640a497180830a3a147c1dd8061245e04a41f38c3480c3018400143bb800640a497183bb001e0ac432d83eb21d61a84210841105ca108600190290cb64b8c1f5896721d50fae28e851f0a3648bc0948409082e0faa1ddc2b10cb61c0a041c3b5000603441b883bb01050fae9128ca88253148428e851f20b23222041c00325c640a41f580618252003c04180610b1d04a6158865b205243ac3508129084210242504421885610461fc91bf0ba10fae290851d245e161c62883e7881248921ddc3b50562196c81481d5252e18cc01c91df1bee41643b743b9800a4e3a191ccdd01a200d41dc8322870f35441c38d3e81a30344699439f8b2a44d219fc411102d035e274818081a3035c068800327ce40d400780d7067d0e5e93e849a81a30e5c677839f000640d4008800d07b60f4428d8d571a72352c02380d108e235146a894711a2a180c2678ae303e220b468b439f8006160c9258cc2872f4f9c00140d79a66457c00140278ca6035c013437d800615fc322925a86971734226863c867b0f0c2b8837a860f0f0c2b8913326e50a761dc807f80fe214a001c00319b901e61da83c5076e335466484090b26021c03c40018a42147c28d83b70976206440e87610fb6000203dd2df07cd000e6b1834b0ae60c1c001803527260a7403d82a11b450c16290851d183231441db84091b2d0a8628d833918bd01ee18380031ac60d2c2b9829d00f60a8419e830519fe30546d38573053a0f141db8ccb1b2600e41b4c0c71ded0cf601a857306fa1f6c41784ff1aa10a866b1834b060e0a8400143058a3a0c12150c0350ae60df43ed882f09fe14741508d51060b133462e42a1806a15cc1be829d0fb2213c3ed88690542151c6b942a1854235ca001c369072e0c1469f8437067a0c1c1a580031ac6146c36e84ff105e214444a8d1d06fe31942f88c5e860b0da469f839706d20c1c1a5807b1ac60c141cf851f24be47ac0058dbb0776333a1cfc7e70ed220bc9cb84ff06790e5e1cf8307072d0e7e18383691afa0ce6290851f18b60ce462643978a36317a1b4c3071ac60d2c29083eb0fe620bc27f807b06d2362428e851b18ba317c2828c650dbe35c21b4cd4b0afa47ac60a8d570792330a183c07b1ac60e5c1b48307277a39546c44369869601ec6b1839f0842113c72a80df08a235f494a83691f3219748ff44518a42170c1f587e1109a1cac6b8444f9a9611dc677442188e611fc68380df084200d41b885730a42113c29c84512072369c26693a3100d114636f8d74889f15cc290851d0a3631c49ee8da707d61fdc3bd903924d21b6c9424421844a35d21cfc39f084200d423993931b690e7e72a800b073e11dc6da44219b0a11746c044138a3e146c63443998a42147c1cc43bba4a6365a1cfc00b1a050e5e6b1807b08de11e49dd8e551b090e1e03e85210a3a20ac18040478a42147c28d83bf008e4e341c943599b421484a16840919ae0f14611434b8006357203dc0031aba01ec1da8d630a42147c1a583591a660f6c1ee8d9f1b8e335402383930fce1f9440e87f107d636b41c3832108ba11bc8b08dbb2236373a1c3cdc70a3e146c9ef84ba86b30f441ea8d8c869701ec1da8d630a42147c28d8d4b0d4a0d641e8832108ee11742378cf71b0236241b48d7d07d60d2c3f9436988124f748dc929486b3358c69c8d4b0d4a0ed428f851b24e21f9c1a5c81d09810cf669f8d510c863512191c07f06a101ee03d83b51ac615dc1f785210a3a146c1908473060e369c2668c51082e31c2190c51b062e)) (q (ReplayFast.packedGroup 6 0x23844b5865b0d1248440ca828b037e23b20cac01100321cca0c9c40f0755062637e90f90caa15fc344401b845a006c44d4173825a1f72000c0010f1904a6000879681a300040ca407f80021db203dc001108101e655284ea80d719fc340861a80c306fc4598216808f1bcc1c7402782061e62003c05b03d1001647d818d02e5000e0018c47147213f461640039ffe28d4619400199ba0344013807f00c200040018d0708d24dcc14e88030ed2371c3f187db05860e641b08cd11ace37241ef839e8007000403f806119ba034401a85210a3a147c22d83b70006110421f80070a8652741c9400381a201fc03083b70002116c66e80350a42147c40187690fc61f6c29f8390800301fc030800300d60004002853b00f6009c0688d031b6a11d4023829d076e333c6dd83df0af601e203fc06b0002001429d8539004e03441b88409010e134c025880b11a620c2030c00300d60004002853b00f6009c66e80d1006a33ec6cc80611b2e11d41838d9e80f71334a30832480c303440138cfb08ea018400280030af604a403cc51d18560014000806b0006147c28284cd12560e5c614406180d60004002853b004e03441da83c300f21a7467d84750541000601380611a0e062403d806b01a2000c0c98d0f069634442ba807f000233ea03fc06b081201fa0c9c0d1004e0184683818900f6063e1e18c1480c3001403f841d083e018203fc07b062d01860c4800500d610bc2049235031201840028233004e147c2c38c6b218201fc522418980f60c82094c5210107105c626406180f601ac0688521010601840948dc31b9e0f0c14e8d9b0812308a094c005000601ac2e68305245201ec66e81691485018603d8cdd01a200d428e851b1ba237246ea80610e760cf2041c07b00d60344001851d0a360d2c6e88dc900c2140441787db0fa60edc1ac407b81a2020c23d807b1b85020e03d80271a0d01ee013812901a101ae01380d100d601ec041812988ea11b4685408399ba01ac013838719dd01ee6d3806b19ba0fa43f9882f004e034466e8dc31a0e11ec180406b9a960014035850509d2034466e808307d21f843ea8c0f00f611d40138cee80f733740688005006a000c334871d0e2e148403d8c4d18ca441c20e8c60810700140358505004e430427480d119ba000c33487170a4206240c9871119fe020c5218c4d18ca059c20b841f0dd230544de8887078a5252065c55f027901ae035851d18b901ae00280030a3a032c0358a468107009c068808319fd032e0b08515004e032c7478cdd00061b6c37e81291a2208940c740cb81a2032c66e418f804e337406880350a4233fc82b8d108253001401380d119ba148428e809118a2105c60c83730252059c67f90391a2104a62908d79207235ca002c51d0a36001463840cb82ce11d46ba40058196148428d8c53000a106c20c89c118ee04a4266851b0a3e31a42908c5307361c24588896716f61ec463c41298a3e146c634852118a60e6c95240058a36306c002802719ba317c63c84b51a0e059c6ba4005800a146c52440cb800a337428d8a49019604a40b48d768253009c74740cb804e33740b3816d1a1501fe66e871d02d2059c6cd8323221901860138cdd1a2205a46e84005804e06041728003000a1bf40308003000a0b94013807f0dfa2e3c21a407f8dfa15fc320861710910016172851b05ce054c2098c5f000a0cfc01380d119f611d46cc4005800a034428d8c5f183601fc0138323076e371c32480ca8193192c1c7407f804e034468884751b91001628e851b18e20b9420c83b509d205840688cdd000619a438e87170a3e146c284800518d231dc63d839b00fe36bc883857107dd01fe66e80d1006a148428f857506a217841f787d506da0ee46c940058a120b9420c83b509d205840138cdd01a200d4290851f0a361024266807f0aea0d4457a87d5043a1d841b68005072633ec9c08d9680ff009c0688371000619a438e87170e22146c6888da11b1e01fc64f862b1945020e23a8da680c3106c20c88c4804f000c041865921d6009c06480610a42146c6298c5f033645fc094916f176206840f6809f031d07b632c90eb0e6a103c250418f8346148428d8c53082a0e6c60d8c79096a35d2094c0c90a36009c030819b22fe2ebc62f80eb000619a438b818f03121c4463d81290006020c32c80c90a36254c2908c5301be43ac013815303d9066e00180830cb243ac06f80c90a42146c6298953004e13440cd851703db205c08188da8337020c01384cf09a2032428d89530a42314c06f80030cb243ac0308cdd0dfa1be45d893af071e02a43508497082a015c26190290336014494088d9192e2b5c8f084ca8107009c064806101d6000c28d841318be07f40f686f309ce068428d852118a6127463c839b0106306a0f6c0eb00c20324013851b18be07f42908c530826201428b86d303d907f6307851b175e000c3348717031e06243888f1109c231ec094c1291491009e064851d0a36326c064851b0a3a147c6548003248a32c42908c8d00c233749529059073640a461f84b51b4e36d46b683e92086009a064c5210a3a032462880c900b2071c07580030cd21c5c290818f03121c4464e8a41189a31648818795065e2d045d382b127ed0326064841700c201640e38003193a08e49d7827d01be1a1c08f81fd0026) (q (ReplayFast.packedGroup 6 0x16400980f680a302d4028805900820464219825c82330144248806081ef236c21540b580c2014402dc041042d014603080fd020601640df80410026014407b81a1117e094402d806d03f610c202dc05100c2010402c8251086901460df803d00a201e40828059008225ec0bf830502a6175c53c8927053e3caa028c5cf12f500f60208061007a005402c81ea807b05d407e8061020606fc009822b01ee00f402d882711420474459403d80c2041407e81bf02ea040c11580f700f20164009803d041a2284028804b016a47842ae83e5008204640929247052d04962f68524823301040bb40b5802603f40818175037e0184115803d041a1de40d888db01ee0c3a01ec04100c2041407e81bf02ea040c11580f704ba01e402c868d0ff6110c66f8817053200f434388dd16ae149203cc041002603f4081815100f2110c46d80b500c209743228119004608aa08cc105008202d412e80610c8a0f9c03c82fb01fa040c0a8812d026a1b5402c81bf024a04648758173076a0b4c0bbd247115505ce343801302e60e6c45594111d8e260436f826308ba1d7a0b9c68726620b4c7ae4119a402182c2304079816a01e207dc041086102d6030815101fa040c08281bf015a4f6c4488cdf0da22ad203cc06100820974322822b00c2054407e8103037e0824189406181fa040c07c806100f225aa030c0f9037e03f40818061036201e6056825680c3054c0ba8079016a041402c832d00c225249598f8480c3054c0ba8079016a14cc07c810501fa040c02c897500c21574342832112123caa03cc0b50a6603e408280fd020601640df80410026095c12f80ad0fba18641f38757036205dc00b81530e0e16040c480fb047e117c4ba805315e601e40f940b5826a14cc07c810501fa040c0df80410026095c0568173088614a40bb80b508be018420981190aaa15348f085791a6a0cb4a08405f80b20402013d185023e03f4081801300be405c46d802683f703f4081801311b607ec3cc44418c322e4a21fc2250c010fb626283ec853b0a744514437a7720af2198c33306622762093c1bb024d0fe61148e0883cb17cc0f240859e960212167c1a1059d06960d181a481c7038c1fc40339f7e00ca0c9c5970325031e06393008837068c20d44138346104a217c12f0f39109609a888a8843004c7c140d5823a0352092c69b0249107e0ca8d948837065c4534413832e229216cc27505b110460b3852e881f094491f43f9892a3a1495c43f58122270c2f089c687e31bd44cb420b84164df21f7c3512189082e34f820a847f08fc10c86c9071d0fae32283e6873f09f41cf8ac118c90fa61ef804487cf484c037801914f50eee8f58ad487730ee490e842315a90ee62be921d1bd64934022823904a237f20cec19d1fb9021e204842b010e134c29d8539009620c21d5cf1708ea3a321d3c90723450e8e115821722690e86332837f04550e7e27e84f518b90e7604f8f28873716c42d94097812e0e66101822a806300c46fa802d1cb50e5e45e8f828727031c03a40339cb600cc7484233843e08cc73a421f843e395a1c8cad900de263a1c3d0510bb2112a0c7c1351d1e48747948f2108ea063c796437d857a252a1b9c8b304550dbe11d897485233a3c78682911df501ce39a807308290db67968b971ec905f602a817c86c3047c06184a080032054000435988aa3e6a17ec6f105f90d46036807102b10d2e8f18fce867f0d8c2a88a2a86732afc2d68ada865701d453441cf8c8a073c8c743258d220d32191c2bf057a2154165828a839f16441e881cf060e01044b94321851a23ca18bc65110160f8218ac60f092641f2183c42516b903d671c80f508890c065aa8300842b480482c88132772151448d8214860b097c103825c860326b417589a0815702ac39942fd8dee0e3a018c0350062375a0c4d1c50312208a176c6f30df20e3a14ec00d002e15ac45b4285a21e318a13ec27d14460a14524829d22d50a1613e82ed00de260c5268285148a1a442118a33069a288a13ec2ed050a291452684af095a09f2176c285148a29341768a4d2282292c14e8285148a1a4473f887d0fa2288c14e89570d710bb62548a42853b0a7451142e7895a4242172c26127ed0b0e43e87a903ed0a165268a2305ee0a12150c7a303ed0a7617b8a4c850b1d3c020898303720d743e79087050a29249fd9226850b01044c1829d083a108c5208a330542019c14242a185c60bb42fa8a02853b0bdc14e839500c6292c0208983050a0a84520429d949601044c182e3053a0a8620b8a3307ea12d4521429d8082260c52582e312ae1f3442f90f514810a26101825e850b02744688a4c84fb29242118a32848b065c819423992c62c1c63684a518f108ce02082290a81085e00a822a809b163402640c38082004c08f909d21a204f402a905f018507f619586e483db1d3c08941d58ffa0af20cdc63b071d06562858bc282fb013c20a414d9d2a11fc7ae4133980a1ada090c98309f62702059c1c719bd02069dc88de8033196c0ca868101020a141448121029a006400f92e3037e337c0be86f90de606fc09e8315048a097430b80b2810305448e381950b06196c0ea87d701ba04cc0df839d010208f402883a082671f5c81486cd238e0654340865b02660b2c1668529047a381437c838f0c7609720cad211128e) (ReplayFast.packedGroup 6 0x1bc211831f00b2071c82f921d0642030c1958f81074e0a7454a89ff01220c0214ec0130c8a23b401c829d0b0a36fa061c423038e10744f792b50b36030a190c423083a016490e8555259e0c84195cf8d0536378460f4321883a01bc211875b0aaa4b3c3098075243a2d8c900886d03930724041431f883a018c7ee83118c8a189c73a8acf15620e444ad8ada861f004c3bc4273957e2ac456d92ef15ad05864c78067157d046601c858e81db0be493281b905c64a243e488570f9621d43de82c1126624c459d83350232436c376816101b21afc35e856d0b4a15243dd82ab054603b4139411985f22cec19a82e309d2000c08c830f185a13c461f430f8ce2239c4308c2a852b1b0c16342918a0a23f2147c291051e3a3414a8ef8803f007c0078b93040a097a144cb2306cd0536144814d1e6d0c0e33790d285970b2c59842c38cea020a043c3b5010e37da14bc517052d0aee1d48630854305dc041429f912631ea14bc5111db90a2639c8e9108ee3cfa13cc09f1d1d05960b282c6845316f47c64207826200e409a8013117a1034422401b80720104831805304be158c0b98041026a00e483180530036097c12e81310e7e068c03a936102122e4c85782b70406223c3ac84348037010401c8ef702e604c403a906300a600542c7825f00361bcc12e887f02be141421a401b8b7a1a0433f80410026097400d8b930452081c8e285a10f55057e03a873f20be057a133c5d90c3902b6a2f82670082004c2bd890301fe041ca0a864904f216dc12f825d0b2607040568205142109e6020857b0c924d7c29642678c6e07de2bd864904ce19242de864907fa477c15981f707be464a0fbc64900820ff48ef825f04ba15ec891935f049a080c1598181073a15ec32485b71f36164c884801303ed05e60bc896884d31d6c882426787fa17bc3414265837206d44c342638956116406f8dcc83ab075417d425b8b2601bc12b834b08bd093e85986ea84930b8c01e42478e161c5431842178456096a0f2c0150e65076e02081db03ca15020edd3830c8a093a0d5c28923c503c684988b0810701044de8be3010630540ed81b901e2318a041cbe3008226f40ed81ab0846318489f92c9010506ae0d581db1e1213a407b85108357317c6318041137a06e40ed92890f9e421c3a781ab18c2097c2df812504ca451c2c88c4d0cd208e4274911d23e906ae1238b7918be318c02089bd0372076c94487c721421f3c3c28419189a085c8ea93131e12018c58784e9047e09440d54247808226f40ed824718c2317c6318041137a06e494487cf0ffe1e14843874f0832313410b91d5244e3c24031823909d208fc90081ab0716094441a8b0e848f317c63185bf04ca31344b38238847f005487940ab80da01c40554217937a42ec626420d802a5012104c24119be001a100c1a3237507ee93690c510850326020843509ba03220fbd43b118608e20fac01514d107ce101906683d706d4277929283b70bdc63141c1891e01b4098812b06e63e0a0c4ca8116962a2c6568a8282ff00549ff417994be29ac2528a6082ef24e470541759a2a0aea0b9c01500820caa0b0c6c30a19054600983ee82670fc413e412585ee16a449e835d0e324fba08cc15323b5040e27491088167431411180b281fb081410b40c1802a0f8a05ac05917d1023e0e08c4a80bb004c0bc405185f20b8c02c804100ba023c02880b5018226444c98311131503068b58af90e422a6205ac98d152209e455d408f811e00543eb408f80ba0be41718059008202d4047874f01fa040c3e5887522d6267c2d680c0820742141ab831f134903f604780b505c606e4078d2890f961e8c2d68634811f02d402e82f905c6010404780f100ce2672078c04100b2019c4d585ad0e9a4ba443d908701fa14c2047c0b500ba0be4171801500b206fc0818b6b0b5a1a4c04781f50f421e943df887927d21ad409982610cd24f14100408f816a016417c810316d616b45ca8041002a06fc0eb808f04ce251c22f817502a1023e02c810305f22dac48c891d008226ac08c8173076a517c0ed81d705c602d42d6808f00ba04941da828d002a05840bb85c10f361e2c0788e9882ef010410c905f1155054602e83b502a105d6460855d080105ce02c810305f22dac05a85ad172a01741da8015037e1934134894711820546a2f8f7e811f023c05e90c903ed04962d681f70f4e1e943e28879079e15dc35a41198082075c22f81a3020b00541ff4103816a017417c82e300821d34081899d0b5a0b0c97441038ac22d9a05ac05d00b22fb41718079a2d631e202ec2e300ba01e405a84b1096e2fec171889301fb13a407bc015030102d602c8c7900b212d45fb84b5002a06fc031804122aa01643a789cb177a16b41ad80a385421f2a03cc3b5002a01640df923105a501761da8059126901462d680a2808f074c023403d802a450a013c247002b01e408281bf002600f4028801500ba08ec013405d8082018410b805f002a0184028803d00f204140df801304a2009e2129286802b01840818041004e02d400a91c100b902d6013806100a201041814027826a014407e8103004e02d4441854b22c213da05ac04100c200540968079037e06c4115814f049208ec067864b0acd009e0288027025a018402c81bf008202d40d8815307421d7205ac0fd0206))))) (q (q (q (ReplayFast.packedGroup 6 0xf66322868a879f164429943c383023c821dbc41115e10bd617a85a90a461c6473842dd835a012c1f0418583720612037c00305f50106020806e8027004c16e435780820d5a122c04104890bce02082f282c301040b040a78082029a00fc041003d0df6009837c84cb0104132415f8082057a0e0c013038106ae02081aa842f010410b40fd808203f21d4c01314210e5e0098396874701041fa433f80820cfa1a8c01306a104ce0208132860b01041824019808200620e1c041038501ae009806a8737004c3cc439180821cf20acc01302b10e3e020845e86f7010421643738026154a194c01306510db6009842e8243010409041238082048a1b3c0411af50d96020928086b7004c8c0432d80821e3a191c04120bd0c460208550861b004c36742fd80821cfa145c0131169097e020897e84bb01044c4425b80824e12121c041133100a60098028848301044c8422f808226c20fac041137507a602089c083c301044e241cd808226fa0d2c041132d0626020897c830b01044c241758082273a0abc0411385052e020898e823701044e340f598e2052c5d740d39d6a046c1db83c31d6d01d688f849300ea0f640ed82e30b264ae46ef85bd083a03d406986ab24ce23c44ba818881eb16f432382fb0c9e48f409b8041263e093c117830d0746095a03ac3d9008201d42c982bd0bfa0be42de923d0516193c18683a304b5037e06f81f481e73cb46f9921d01ea055c7868f2f23a23c841e181ef1da63a3c90e8f21006e15c41bd87d5208a1914786804100260fe40ba8ee7045a03cc0f093a91e4a073410e825e81e705d4120824300a6191402081e923ae167417e80f3181105d6020856481eb03d40abc1db1e5d03d67478df3243a3cb479388e31e1a1ab47908571006e07bc76983c306f61f6c40e90d7097e3c8c243846480df08ec12e40258026011403181850d0206940568257004a1064396878707ae11f418881e116c5009632287570e0a06940c28681008a008c01e88ad00de004c05682570832143c191807100da00940ab845f0e52414415a8e5d170203a40ba821101e90c8e32288ad0eae0e3c38286810cfe0114009848900a60b5422a8e09056a0e5c2ed41a5830a1a0402280230c8a22b43ab801303c624d49288f170c923e0454a8257034a0e3c5e68da8834b1cb470d8786830b0114011803d0c8a198a0bdc88912e20c8a076d2311545007632286cd14f1000e5e880411362000c3ad801d01da0d643a78c1e81db071c10a9108803b000c0bd82e30082071c3ad8269042a0d5a001c17b000601044db8c45003a03b4623401d82f6000c17c8b3b185a1d5c00181a5008226dc622817b05c628e42b7801d030a30dc61f86a10d960e3c30b835b184d06960018059183503b60768c2c82f7000c60d841d023a10ac0e380230281000e001803d0659000e7c0916b112613a4001852b0c8a01041b2817b05f2500c3ab852b0bd60e3c49186cb178d05ee3ab863b002604740df817f20be01d4169817b034a41621b2cf81112613a4001864523890cb67c0916b112613a40018645238a13a43ab852b0c8a500c1c786cb065a10ea001c0030492000c610889309da13a400a87671831000e2958f810006224a1adcf81013a06e41ae8a3911f62b1c1ad825116190d6e3e390a10f9e1ffc41a9313071648045ba435980b230547c08c1f182e06e41ae87cf0fda191425492230cd217c453d89df173a223460c43579842307c4d88c17182a12a45b4434b8c8a47847a3432d8966360a0f8c94d18f5077e21f816921f5073e04184f904f906060c081cf1e5d06060c08f291caa4f9c747832d1e61060690e8df307b63cb472c804103021eb41a5862704ba08b491b81f11dce08ec7694181830248741ed83d11e4639647968f291be61fa43b59253283a121c79386431e4a0fb40ef434ba43a0f6c7968e5907a23c8c0c085890ada0ed43d6884b0b5e50442ac9035001a0d6484b822d047648dc77341819e560d2c8b0818086973ca42c1834b1e6106060c08c9904f90d2e2378082865b11dc041432b81de020a190c23d0406218a180d21d0dc50796036807103c9091663c824513810bce63d9227138d0ac60dd91d92175078e158864903c60bcc44f8f81243a191418f42f38c8a0c844ba821d0c9618ec01c803b0c92078c0118f8110b60c0415a83ff113a28b418f859b09320bca190c06f1dee191490e864903c60c7c7c042f3856a2274179865f0926139c190851301850c86322850f14f10c7e516836d07860ef41d38fb91fa50c0642d841b05690ac610e806f053a014c11d905f10d50a763228974848b2c5446841e38c8a39d2061cead0105008e90e806f0846071c06180750c760c04322802303c6091408e813d00722e4c129c22b04ad09165b1830083c7071c322805320c600e47c082451d4a166466f840f1529008e0378423038e10741298053004608ec83181e319be00e41224253838e0c041298fdd16c644b415888ec84a701bc211841d00b2071c061807520be19241808645053a3e041288253088e0c7c01c83131fba0adc68d809e863f091415f912a8603487406186491f1a0c04128806f084610740318c1f13622f443a788d1058a026c58540a79362304c5e88b091f16184405343018186108c90e841d00c60a7403780ad1f1a2b0c4d8429d86ca) (ReplayFast.packedGroup 6 0x1640e38c9d220a107420b8409035e183c03f409382ee395410d407f813e06bc041807f077607ec7cd817680ff01ec04f82e30b7a0d5c7f18f2c80f701ec5f2800117a22fb425785ad021a071c03f8759193a020c0498be680ff020c03d8be500022f445f684af0d2216b403f8b8d021a016413e8bef1d561d0c439819e80ff00045e8810d00b209f403d8be500fe2f9c05a8bef17da16b434884af0e86020c75591651daa1aba05ac07f17ce00045e8810d038e01ec5f2875917da435404185ad012710e40e1945f1ff501fe03d810d052201fc5f5800117a2043402c827d0f66188427992a1160a4684229407f82ba1b5c03f862100022f44033810d00b209f43d981c700f62f943ad884721aa10745f0838d074a38ac08a802305f22d9a03fcb2b01262fac310800117a2019c086805904fa1ecc0e3807b17ca09a420e84e917c202741c690bb0efa1dfc3fc8857080e1c3c38a807f17ce3274041867717dd01fe0008bd100f62f941c68621013a019c086805904fa1ecc85d877d0ff2101c38f87810fd6052412a807f091645a42d68bec81273f740008bd10c4e1884033810d00b209f43d9807b17ca2fb434884af125e47745f081fd08cd0006086841700f62f945f6869100023aac086842317d616a4279808309521abc43c885f21ea2f82000c07b17ca0434000808280f702d403d810d038e024c3ad821504d1024e03d80b50d4204340e3836105f22cac5e88bed0b5a0b8c900838b21a21884033809304fa1ecc486891117d61d2c49792a117c22c1405d81d7288e0aec3d387a50f461c6430286070f8a1e1443c885d0d6239c41e580bd187615dc336809120dd02ee0d5824e816b01ec0868621082e48045f0838b17da108c5f580bb1a19024e086852b016901ee041810f03ba076c171811f021a071c5b3834917da0bec25a869317a2108c20b812717d60a545f080630b5243d43048c9710ba216403d88750d7603640498eaa83bb04341ca806317da12d40938bd082530ee414c410f96ce2fb4087810d00b209f43d9811f038e020c310869305de049c5e88c930b5a04a420e8be121761e043f58875079a4d5c35a838b17de19a48ff92a5193a28340a6412997a216b478b810d00b209f43d9862117d60a542de92a1125e477471f8b0517c2075c09a81ab1d86027c1094127821a016413e87b30c42108c20b8beb125e2f82087c10d0c42018c033839517a20b8c211841717da2fac5f090f50b52043a086c62107b62fa40dd8127021a10645f08bed0e9a0c1c041946b059e341441b806310ea04a45f2820d03ba2d9c5b190190c5e2fbc334866283bb083417c9321073904a65f68127021a10645f08083060e077417c812883bb2fa4093810d08322f843108bed0e9a51ac68282cf106e21d4348944f0f822d9c5b181dc860f3f745958be917da1d34093810d08322f8431081bb010651ac33a82cf1a0a4b9c41b806317ca20341068f1704fa295427c80ef260d0b3e3108be90dca2fb2086cbed21562fac3108be9010616a497f810d1d5507f60eb81aa824f2fa43108bd117da12dc033812703fa040404d8b05059e09f4170c05100790b3e310809104a22ac2094cbe90e9a0ee431084b31a0a018c14c410d8c421b9441c885f0db624344888beb0b52148c31692ff0c0a181c339866b068e41ba000c41717c2016413e81c7193a2f9c88484e908462fac21c8001165603bc5f684a90cea1214407885f21e90006310841717c2027402c827d038e32745f3814908462fac3d9800105f22fb45b390f50692045442f81288003105c5f0842317d6016413e87b30c420004031892f17d900060e38c9d17ce10e4310841717c2027402c827d02921ecc059914d17da2d9c08684a906920004487429597d61d2c5f642878c46119a055c015112e02ac11f4283a3c6119a120c36515ad084e8e78f28840307dc90d813e83ab065c0d081a3027a1fec86241b7864e0c741998a14836706048e8414f87d6053a0d3cd470785067e197829483371b3443f419983320b3a0c2c28d000d02be10e8b90812f025c1a1406180c202ba0a9c3db0425053e1ed84e481ef1c4c6e640c98af617ba050c015033d01d61da805f80a2017a039c5ad135d014603a807300a200541ff815300b20f6c4708947037e4554910842b0c2e0be407b84e905c619249b789751722192c86e818b07a60754a38836b181501ce00a83ff029e054c02c83db00ea23844a381bf22aa10ac17c822b04a20e848da862901920af403993e706d6020a03ac185002a01641ed81bf07fe48848aa894711c2054c013805507a60bec5e6819b014242cc1278b87087a23c459a8075002a172c5a5814d0b5a273479640a1837e295490583b10aae02820cdd47125a6482c170418580b210ac30b80f7002a0ffc4a38201082a17541a5880882e7192c0cd40e1836e06cc120403f820e00fa06ec31106c6061419f400781ba164400381db07d1037624f80070c8a0c1c2de400781ba076c0038293034e2d2a06ec68711020f6a003c3db01c205cc06e82870aae076c0e3800681c305cc06e828307b61914183846703561122003d0f7218a001a06ec0dd01c20f9c0ed9113093d0f9e06e85910c8a076c957813e82e70f3c1ed81db07ce02cc08e817302790f9e0e383da87c709f456d809103c10f6e32283cf0201)) (q (ReplayFast.packedGroup 6 0x9f414d8abf045e0cdc078404f883a018c05382e104fa0b8400d841d04b6231c32482570c761d6c01d8039001a191411585670e5a20c40c783a702ce034a00dc6490035010e46780428037031c831801b085602dc30b8369070602e446a837f009e3f7432583931f1a000c53193f6809f418c0278383003610ac1b480b7017202ec39488d5018e1914a0c805306460c3c031828d05b22d8c0348f8d1d1a0eac1db89768173418c02780530171031e00d842b20c6013c05b8053118e02e405dc83311a902e6322822b071d006e05c841d0706006c1b480bb06020e9c069816704f902ee03180a78006029a05cc3830036418c0278023118e1d6c88286452832014c1b4839304a2110405c80bb28e2031c14d806f051a396c726941b1cbd031e3228301063e0e9c30080d2817714140ae927d16ed02e61289063009e008c4638053072611043ad9105038e006c1c186450b0a02e4282815d055a063a05cd063009e231c029839302be25bc108837c816f185c0be40b58b464162054c3c9077a38b2049d2630105024602581c715da3bca043ce45077e401a03ec8f10502024c166828d00fa42cc9dc86d702e6024203ec8f10502024c1669059015201f404340958b7a0bfc796407d850204dc5a78185051a0a2403e80590682029404a407d80fa0b4c1998013223205e2054c09304fe03940438289020a025614681b681270fdc140409188a6468423340878436020a03ecbf717f643447604077845a131a01ac0351cad01a60348f0e803f0f6c322801f17fd01a690e8df080872b5c56e88cb04de2a82016c90b1be5000603e813505c6012c1f084170716024c00081f50c42012c21181570c1200b402c827d076a03ac0da93eb0f9e1e4c3ff8407031a01dc02180690ee21ddc04a83a3020605ba000c093005a04d402583e1071601f402c827d025a0b8c21183b501d6071c05c8091016e000403d811108ce021c17c8c7d16924a2419987cb0f9e1ef43c987ff080e18342f38e630b3e0824168814502e213a48848c7f0ce20aa2043c04b00b204d421180868003012c000804b026a105c49f893b0846315402c827d0122024c05c83e100fa0b8c4ab87530f961f3443a885f010e0be462b8b41127a049417a86050c0e15cc336906e810f2dbc04394108127012c2118059026a37cc043c467174a027c101805a80fb04d402583cf010e0f8404980a91c82388c71a8e49279e2e1c03e8c0f1c0e08b43ea8ba50b8e411410e81fe815300b40258135010e024c1108487082e0f841e783b50a56506479e83790fb620747ad8cb303ce3d84a1985390151024e09a804b010e0f3c763408780960f3c0fb80871eb63da42398082810f012c1e78f3c80ff33f422594070361012e02a81db00360164025807f05f216f472a82b322ce3cb404f8087014a4792043cdf708922dbc05d407f80fe006c72a945f083d01fe02a804b01d62cd460f8c1d00b209f417181c700f6061c3e587cd10ea217c043807f09d2442417a8c20810f09f403d81870f961ef459a8c1f028e05245ce8c19193a308417282a480ff01ec13e8c1d045e109c3a987b8809701541348e5509d201ec20e875b00b209f4171801b00fe0be41598649000a015c50380870096024c04f4005845e307c5b88c130e9e1bec16280050f8e058485082511fea2c22043c057140e021c31d809f062a024e3c8851480ff01541348e55083a1d6c096801b00de015c03f823701520c6c1d7407f8036015472a806f00ae107418d83ac80af517c6fb40558036007c72a8298803f16f402a801b0166007c1ca8e5501061a1c99583c716e2305c60f8b3509520ba47d34055838e006c0a08223003e02cc224839500b21d6464e91091caa1cc4856800f00aa157c0e4828705d901562c58dab07f5007e0838e5500360e540e380590446050486280b30516007c1349109220a0dec391872700fe3c5c02b84e3073e383c7c983c500a9015e3fa80e300ad01fe4b68ab900fe37dc42180e31f36116203fc5b50c72098a00fc01b1caa0a6400d81c700fe02cc8628e55072a016429c85bd003e327485680931bee2ae47c880828127211c3668083013e024a00fc4490036071c083828b00b20e5428a80b5032646140e3801b020e0a2c00f8466816b0fcc384846680ff006c0e381070516395403f86fd07b101fe14c81c7028203e4115820508cd006e0e3803905fa04d4011812b0072071c02c80db00fe4414224801b016902ee0d58466816b418c029832306d2068c28a815d09aa062c1b9812280ff068c09a80230e4a1c9c3ac807f016a47fc20a820700a6395402a819d045102d601c80c680ff008c224405580f63e041ab404b816a105c03f81c7193a012c1d880550a96020c7cd83810a72373202ac04b0762155c2a5807f038e32741c280831f3614e4131404b80fe1c8c3a0805904fa1ecc0e3807b001a005c02a804b05162d0c0a2815d05c603ac04f835d0f9e1e4c0b884e90ede137c72a91cd0572020a05ac07f0eb611248858059038e0f5c1ea80b50096057404f9410816b02d41e881c7193a0ecc2ab80831f36098a05ac53900ff01640e38c9d220a020c03f80b507a203644058f9b0dae0d4c05d40d9838e441403f80b507a20f541eb808300b20b7446983b309a243140ae831b056602ee04f8176816b1d8c26b88f480ff) (ReplayFast.packedGroup 6 0x1f1c3e187cf03720d146298c71175e03d404e908301a22d1c08a82f916f5007600d807b05c6488c33780828023002c075801b00f60b8c006805104fa1ecc05b8011288a0d743e587c910ea215c0218aed06ae003400580eb00360b8c03d805104fa02dc00887b3288a0d743e588750f92215c0218aed003a07840e685ad26790076005801b05c601ec028827d016e00443d9944506ba1f2c43a87c910ae010c20e87cf0f0a00ac00e803b0ce201ca021cc7918f60cec0b280828023002c00d807b05c6014413e80b7002210740298c1a8023006c028827d0f66003400580eb00f60b8c2158aed010603bc008835d00861f2c43a803b03c207342d68afe8077006c03d805104fa1ecc171800b01d60034215801106ba1f3c3c28aed003a00ec1928c4e8077006c03d805104fa1ecc171835d0f9e1e14251401d8946315a008caed0e1e1d3c0f08c1f18ae31b45a5870d0f122df2005c07b00161d543a781e118f21074211804b18ae003460f8aed00aa019c636891f06bd002e00d807b0c920b8c322801d083a108c02c804b001a09f457687b306ba1f2c406803b0106010c02a837107060e049f3800b123e00442a785f10906115c27483c108c50156211800d0c9210740488df68087108c025800d15da01ec1ac822e8077006c03d82e3003a016413e87b306ba1f3c3c28423083a010c19d803b23c9010e00e842300963a3a00ec04304a2006c03d82e3003a06fc00a915500aa07a45d785e30f8e428402282f9168e0c747474055802a035c4a1401d8086094400d807b05c603741ae87c72142007417c916b008b01ec0f48c7916222dec3499313069a314c20c8c1a803b015400d807b05c603741ae87c72142010c00e805718f22d1c02282c31d3501160f482511622026c00d807b0c920b8c09a804f00ce011420c8c53229e075c5d44057803610a403d4055803601ec02182510c920154159813522be007454d83e11bee011202ac05504fa006c03d82e3055e3a3c04f833b029e4fdc0f840559d1e007613e801b00f60b8c04f8829066623ac00e40438086191451640458a6e306a021c01b0c920b8c86c8423009600340b083391bd100fe55f8419159d00ee08d802b8946316200dc01b0251009602a813e8047314c0f48c79013a0bdc027401b807a09f403d802504a2003420c802300c600ac00d824511261d9409082b118b1006e015807b004a094401e802316c63f7406a827505ee006c63c402b80f60094128800d083200f40118063007600fc17b802a807f00f401280630046003420c8251007613a400e809f0db609f403d821d076a0f7c3228627048a01a427c8fa906ea1f6442785e91f1100ee03d803b1126091201dc07b16c63f74105809f21f600ea012c257007e08ec00684190046018c012823301b1009601e827d001a0f7c011862716c63f7416d8025010a010c79680d303de39aa01fc00d083200f401180630c4e09f401f8b631fba009414e9067008500fe10f80d880570a1413e400380060ee402284190056000e022841d05c610640288003183601ec049827c8007011420c80510812192401f8003083a0b8c006805305a6047c25092a50e5a4f9c32191170a2202a40438ff680a701ec13e916b03d2019c053403f808a106420e80bb04e5000e02284190176000c55f8045083219240018409001a0744022841d01760b8c86c4003808a1064204840d001a1914128864b00ae000c037803f045639e446a8a3104f641ac94f83a8808b4144322822b008a02ec063842315ae0b8c86c805315b5031e02282e30176052c5678161013a01ec4688ada808b011406d80c70d4d036e14c803d00c64144322827d0456011421180bb15ae052c56780e121761e0c3e6807b268e2b6a022c00d0089036656b807b02960ac45674045808a031e8288490817719144ba80c70176414420c821d21ba0dfc36b841d02e61a3c06c821d00a20a6c06e83e30b5a4bac1b240d9801a04a2063d0510832003410e80c681a708741f182f700f5031e17180448177414420c800d043a192447c85b88057003414c401b979e282487d400d801a008c170801b007200ac16980bb16c601ec7ee80c70a6e00ea063d277013d02ee01582e104fa0034011801b00723a3403d82d3016e31e460d81e9064a31a205bc6ff0a6d00ae170827d001a008c00d803900c600ac7468e57014e05a4449807a805700ac9008b6280770bdc63c402b8056003401182e1003600ec01c86450106373428785170eae2332015c2e1003600e4006827d0046078c01580630c8a189c05b85c100f602ec0348e8d014e498c449906102d239ca05dc2e1001a02dc2aa926d023e008c13e81e30c8a189c5b18fdd26ca50c4990834f087a010a05bc00d004610ac05b80bb0a96167c30f835b05a62d8c78b40bb85c2006c01c800d24da047c01181e300c61914139808301722d8c9b2843d286102e61d58068816f164c8b940538966020a006c2e104fa0034171806300a6029e03d8c7903d2013c3a78fed01362564139405380f60b8413e82e30125013e63c88d103d1003602782e100f61074171806304a200340298acf0296027446883e280a70b84324807b04fa0cdc0c7400d85c20b8c3ad910509d2192403d827d0f66014c20e812f026e006c01d800d074e4ad49678831075e155c267819080a7))) (q (q (ReplayFast.packedGroup 6 0x48c409d90cd023a011c37991e1206a01a4454800f21d23e8410c89750659011e884853b0a0a01da014c02f2212141429d8759005200ec311891b010248c409d811d008e01b2040c02f221214ec2828759005200ec48d806d007602c4311800d0de60bb432b87090abe129c4378a55027900a601791090a0a14ec3ac805d0142056c04c88d300e200a4042808280531bcc04081c5041e05640aa92a504060c3c01481b104fe092c45440858142442429d815b11a601740428bff0bca17b2042d2b12212141405080990a76056c46980a700c6105c0e9811d04f204f4171827d01de0212053d1ff15460daa050d109000e14143ac81090e021b1c041889901ee16ac24a890115d9026688490cd0a7648c40ad809905b901de3fa8289010501b644c808280634a249f5803080d306a41654009806e0ed42ba8008806b020c03180b90142018c03483cf076a01b41cb812b026210840e08e75116600d412b8ee51e3a01dc78940a180c602e40348f1708b6037c78a409b843a006a044cc210b5a022204ac22d005d000e00180948133000c100404180060102049c003183902460018264811f000c0d540898006023a043c00306090216001839080ff000c36240798006032203ac003176901ce00182de80df000c51d406580061852030c00322cd015e0018b3c80ab000c9c3405380060ff2028c00314dd013e0018a70808b000c4fd404380064aba01fc00302e900ee00184488063000c63e402380062d22008c003191d003600186fd001a0044011850506fe518412682168047000c018802301f610342048101015a004446383e10c864a9411c88aa8063000c07d8409015a004401885fb122a4a9411c403180060a0a017c00308cd008e001819703420e1c37e80fb19fa0044206826704a5004637c86f30a32004400686570dfa0bb495190ed0456006a008c0030022040437c800d23c233f437985190cae0bb437e801b00b610f4a3282d504d9006e00184528023478400682ed0df21bcc28c853b00fe0b5c982400d8006102c9d1850501f5002e0018100800b03ec001c02f0016000c3ad910509d2008c006804b15da192420e801b00a2004417c82e300f609f400281a722520cec2578c6e805f008c00680030096002c0e3813b219a464c576875b0036004417c86490c8a02bc028935304a205ec39b82af282243a404f40038036008c028800d00220be43248003085609aca08802f029e027a017c0030036004417c8023085609ac028800d0c920a5a011c01b00220be432482e30c8a1064211807b004600bc06080af0302037413e809f0676053c6408add18b22dfc08d928904a208ac04e87c7162607e485081d9046900be01186490036004417c83e116de16e403d842305c60304a08827d013e0cec0b6814f053d008e031801b00f6108c20c82e30046224c27480ab039d00760258aec8023007401780110eae160c31d883a802300bc008802f004e20a40c0402f803a006c00586490c8a189c0178063001a04d409b812f00da106421180330062095c10e803b045618941b38013118e1edc29383510186027c28980f31e423a8436d8e7a807700bc0f2800c806300bc006801b025e09440308251003600bc09a806300f600740058649006200ec099833101e500ee018802f003604d400586451cfa394423a80828063006c017800d0846037413e8251026a00cc20c806300f60b8c313803101b20cdc1aa87cf0f921e143d780bd03d2498c3b282270132396a018c251005e003421184190036018c00e866905c604cc03d80dd06620d543e587bd04fa03641b281df055500be017801b00f619241718627006200ec021804504a2058401f814b08460f8404e8ad70716224c842875509d21f3c089823f210e1ffc13e91a903d6100c04686a2808b028432480450b72006c03d82e304fa013c211853502da0ccc4498b46809f1924022802f167d0116017801b00f6002c32482e303ae033c0cc8b87094205fc1f0822f084e2c246e28611182610741694043805e19243228ec700864f3c1f08027084e3cba021c6450036000c1b6817f045609f43228e67007600c400d807b05c605842118093048100ee3248645043a095c01d836f1d8d00ee10e82570c9219144ba823b0b720894a084031806200bc32280030c4e37d46fc8e030b86199c2f3402f8c92002c1da800d03290076017801b003a108c0258b2c803b0074215801b00160bec01d8ae3047100ee00d82fb003a10ac31d864b0016192432285850472020c89e8a550d421dcc0b9830d2202053200ec63b0c9600bc00d841900a201bc00e81530c8a00ec383851080771924044402f8036003409a83dd00570534041401d80360bec20e800b003601d4414809f20e60b4a008c3dd0019002e00d807b05c60044211800b22d607a2005c01b05c601ec0088419084601e400580eb068a06e494487cf0f8e428402b895112aa314c00e802b013a047c02781ed00c600bc032817f04fa09040b1808d04a2034458880cd1fea045a015c01b00f606e4008842305c61d3c94487cf210e00749138c68803b006c03d81b905c64a243e390a10f9e421c3a78011084610640059223003a0bcc015827d00ae314c04e803b04a2011417c832b168d00ee03d88fb15ad00ae00884230832002c00d807b05c6000c5d883eb22d6) (ReplayFast.packedGroup 6 0x80c017400b803e0014005802f0032002400381c1001e016c21e8205002609dc074836b12d9007e1ee8019800a00a4017400b800a00bc01a803b00b50026178807a800b000c002805f0012000400f802f0036001409a813700160a3417182fb004201f400c80230cb60c8423082d280470a3417d800103364c7c45d802280130014005828d04b2007c049807b0ea604d403e8f2d07863ca474780090cd201bc01b81b30a5606d4092837680470b4c794401f804e007a010c0731eb1002603d825918423cb403a869500dd00160048023026a00bc09b812f00ba01c41cd80b1000900260118137005e006c09a843d01fa08ac0048013047a149c90e836a8013008c00d8137005e03f40098135001608b4115823d0406231c42a8527028a372c5ed921d006640ec19e87d50f3e20045ed8dcb00f60d1404d828d05c60bec01082c11df639647478ed31e5e3c9c01880090396493c24587cf036a012406840238182007e01180eb005e006c03d803900160a3417182fb28220ccc025800101ba01943e587bd10ea007c33482a704c21bac98f819b0d1e05e45928a19004249e200fc2e3001600e4017804b000200fc03d828d09d24d844498a190d9a007a011c07b0072002c14682e305f62cb48c990cd01ba01943e790872822008c18e8333016a01145928a1904be0b9c50b403f808e00e40059411003600bc14682e30096000438391c5280619a43758043007e4b8a025c07b051a0cd4199938900aa097449b85a9011e4b2452940478072012c0234023803600bc10183190e5e008a025c669219a006c017800b051a2cb4343804385c601ec06e80650f961ef414691c523a61bac13082a3008a010c59240478072002c383941100f64e2402a85a92271008618e833300fd002e00d8047000604d40178137001650641158625047a0084041836b0a4e004c03040219e76039c7ac80211d31002e0178003030208ac101800a800b01640024047800e08ac017820300825044184809e80871d2c092403f8346008a01cc02f087a006a005c3dd0016000402c82c880630d549628090804b000c7c0401f805e006c31f8022803b108409f40118096002a001c3b50062009400e8031076a00940088059000200bc00d807b00062f3c101801f0455000e1da945f060200e40014025876a00c40258024807708ec6f5402580f6006c017801100620164000802503b600ec1cc8bce80770ed4a2f81a7076a000e0018e8f243a084a012c07b003600bc008803100b200041da945f004a2f3c48b81f32342080c330803b007e0cec6578ca7171232d41759448807f298452d89ff2892299201dc3b501120cec0284025876a517c79683b500c10046018805904fa0ed4a2f8031005e0094008807b0b5a0bdc0518186802301ec3a785ad00b2000404882f706ba27ac3e587cf03ae21d43c2803f0946010c01d8010808701ec047804f1e5900fe17b8001007600fa012c07b0e9e16b4018805900020094048806705ee0d7401f87cb10ea00ee1188082804b01ec018802505c6019c0318059076a012c576803b176e1bec13e403b895e0732012c06300620ed40124031876a002a014c43d1bd5008e00d9325005d007e0ed801e803310f40174017856e0a4c003400f856a0a3c003400d85020afc003cb2b1696008c00381a503720034000800f082e2d44304893c801f1d3c00781a50372005c9bc8124802f001c0d2800d0676462c3e787c90f9a1ffc42b885f0106239447484fd058e0c0c624841721262d0438a86bd0d7e091c2ef808d013a1012003c00d0002001ca2f805700b200bc04b8f2c801f0164006c00d04862cac0078b4703762d2c00b8023168e13a43a883db0e0e19a409240178306003e0118b47228e20fc3e88017165500365a3800d1656003c1248892801b00345958b47001e008c0c481bd217220fc3e88017a13e255a007c00f001a09f45a38b2b071220fc3e881bd09d20f6c0c18b2b16964714383928900320b8c8cd8b62801f3f2c5a3400d96962d1c2598b2b1fba3772000d1092562005c007850504fa0004171806901d613a403d87b3006202943e7809f0f261dd489d8bac8003442400780170a0a4ac400686f322be491415981f7009604d4858800107c200a482c8b6f0b71005e0079109009614ec035803b0de601b403b80470216041c03c80810626005c021909d0051020602190c480ef0544874406d801e4ac481481190165011e01d8903001e44240ea815b009614ec95892e3008e216c059912d04120352023c035013e2bca01dc06b00d2003c88487590a0a011c958803a80870704021406b80d2003c3ac92b122be487419480a50e0202cc41e830a80d3003c1e7804a808f440492286c70e0100ee15080a5013d003e007803b008e01a4157801b033600ba034c01b010600ec0079109008e01a40ed822b0cfe1a04282875900d61894062836b0d021bcc551808704e101ae8848069008e141429d80ed06d501a6958809f0301011e8848047243a00ec0ed800f0a761d6415e80a526c20be48c9888e808f003c8848505008e020a01dc00f00760afa023c437113100ee007867f22121bcc29d803b021623b409f805d00e20ad4432802e8077003c884800d0a7600ec03580cb05d900a63ac83170359003e88480070a0a14ec3ac92b1005e00a490e813f2326)) (q (ReplayFast.packedGroup 3 0x76c002945f000f002c1ef8015000e04fc00a800b015a005c2be8591076a087403d800900a63c747868f0f00420cd46b5800f20d217147724007802a00c4005813f0026016c00c8041000e0c3c0a1401580160f7c01580150b22002c015801f07ee025401c82c10afa07dc171822b017e00b404592a7004e042400e8f311da62f2c3ea879f07aa0134791401f805600bc005801f0026008c01483d5075100be2c880388057002c0fb857d0055002e2c8800a803b012c0174007803a001a018c02f0272001a014c0fd005d009e14686ea8047001c663802e80430a341f2401f81fe001a00cc205005d004e0838006801f) (q (ReplayFast.packedGroup 1 0x1c0018005001a02b4000807b004a3c6c7468f0d00ea224c01e816b00dd000600280070002016403d800d015a000c7c08c211e363c3419d806e800b) (ReplayFast.packedGroup 0 0x36000400380108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30697 : (runProg 6 (evenMask 217) (s30697,get4 s30697 0) p30697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h70 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,Z7839,(R u1 Z3 1)⟩,⟨Z1048,Z5117,Z1048,Z1048⟩,⟨Z1990,(R Z5740 u96 96),Z1990,Z1990⟩,⟨(R Z2805 u102 102),(R (R Z6761 u18 18) u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R Z5329 u96 96),Z1274,Z1274⟩,⟨Z2157,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2157,Z2157⟩,⟨Z3009,(R Z7006 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z491,(R (R Z4478 u38 38) u102 102),Z491,Z491⟩,⟨Z1454,(R (R Z5445 u38 38) u102 102),Z1454,Z1454⟩,⟨(R Z2370 u38 38),Z6140,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u94 94),(R (R Z7219 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4757 u96 96),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5632 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R Z7633 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1085,(R Z5138 u96 96),Z1085,Z1085⟩,⟨(R u104 Z2066 104),(R (R Z5760 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2850 127),Z6845,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4126,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,(R (R Z5354 u38 38) u102 102),Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R (R Z5848 u106 106) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7122 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4544 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z5525 u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6182 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,Z5668,Z1800,Z1800⟩,⟨Z2645,Z6595,Z2645,Z2645⟩,⟨Z3508,Z7677,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u88 Z1161 88),(R (R Z5157 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2105,(R Z5781 u124 124),Z2105,Z2105⟩,⟨(R u104 Z2899 104),(R Z6876 u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4262,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z5374,Z1341,Z1341⟩,⟨(R Z2267 u12 12),(R (R Z5962 u18 18) u82 82),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3127 63),(R Z7163 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4592 u38 38) u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1519,(R (R Z5551 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u49 Z2510 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4872 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R (R Z5691 u106 106) u124 124),Z1828,Z1828⟩,⟨Z2700,Z6672,Z2700,Z2700⟩,⟨Z3575,(R Z7722 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1235,(R Z5181 u124 124),Z1235,Z1235⟩,⟨Z2141,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4378 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5392,Z1393,Z1393⟩,⟨Z2343,(R Z6040 u70 70),Z2343,Z2343⟩,⟨Z3196,(R (R Z7186 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z671,(R (R Z4618 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5589 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6230 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7288 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z961,Z5085,Z961,Z961⟩,⟨(R Z1868 u108 108),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2768,Z6739,Z2768,Z2768⟩,⟨Z3642,(R Z7760 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R Z7845 u108 108),(R u1 Z12 1)⟩,⟨Z1057,Z5123,Z1057,Z1057⟩,⟨(R u104 Z2004 104),(R (R Z5748 u96 96) u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),(R Z6818 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z5335,Z1286,Z1286⟩,⟨Z2191,Z5823,Z2191,Z2191⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7028 u70 70) u108 108),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z502,Z4510,Z502,Z502⟩,⟨Z1471,(R (R Z5464 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2384,(R Z6152 u108 108),Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R (R Z7225 u18 18) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4767,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5652 u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z7641 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1106 88),(R Z5143 u96 96),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2076 104),(R Z5768 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2880 u40 40),Z6850,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4146 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1313 u18 18),Z5360,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2245,Z5853,Z2245,Z2245⟩,⟨Z3087,Z7131,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4556 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,(R Z5532 u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6188 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4853 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1811,Z1811⟩,⟨(R u20 Z2665 20),(R Z6612 u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3515,Z7685,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,(R (R Z5161 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2121,(R Z5786 u124 124),Z2121,Z2121⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6881,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4276,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,Z5379,Z1369,Z1369⟩,⟨Z2318,Z5995,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7169,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4598 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5556 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4883 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1838,Z5704,Z1838,Z1838⟩,⟨(R u113 Z2727 113),(R Z6683 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z7727 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3847,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1248,Z5187,Z1248,Z1248⟩,⟨Z2145,(R (R Z5803 u38 38) u102 102),Z2145,Z2145⟩,⟨Z2965,(R (R (R Z6916 u18 18) u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4387 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z5399 u106 106),Z1398,Z1398⟩,⟨Z2348,(R Z6080 u70 70),Z2348,Z2348⟩,⟨Z3200,(R (R Z7192 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4654 u106 106),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5601 u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6307 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7292 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5093 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1893 u38 38),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),Z6745,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3649,Z7765,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5128,Z1064,Z1064⟩,⟨(R u104 Z2010 104),(R (R Z5752 u96 96) u124 124),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),(R Z6829 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1291,(R Z5341 u96 96),Z1291,Z1291⟩,⟨Z2214,(R Z5838 u106 106),Z2214,Z2214⟩,⟨(R u63 Z3024 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1493,(R (R Z5477 u38 38) u102 102),Z1493,Z1493⟩,⟨(R Z2397 u106 106),Z6163,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4795,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R (R Z5656 u96 96) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2622 113),Z6568,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7647 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R Z5147 u96 96),Z1142,Z1142⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5772 u106 106) u124 124),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6854,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4162 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1324,Z1324⟩,⟨Z2253,(R Z5864 u124 124),Z2253,Z2253⟩,⟨Z3093,Z7136,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z602 76),Z4573,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1511,(R Z5539 u96 96),Z1511,Z1511⟩,⟨(R Z2475 u40 40),(R (R Z6194 u18 18) u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3255 127),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4859 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,(R (R Z5677 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2679,Z6628,Z2679,Z2679⟩,⟨Z3536,(R (R Z7692 u94 94) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3814,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1212 88),Z5166,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2131 u106 106),(R (R Z5791 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6899 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4280 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1376,Z1376⟩,⟨Z2328,(R Z6011 u108 108),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4605 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5565,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7279 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5074,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1845 104),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2738 113),Z6695,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7738,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3858,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1260,Z5191,Z1260,Z1260⟩,⟨Z2149,(R (R Z5807 u38 38) u102 102),Z2149,Z2149⟩,⟨Z2978,(R Z6979 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R Z480 u12 12),(R Z4426 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u20 Z1405 20),Z5404,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2354,(R (R Z6104 u18 18) u82 82),Z2354,Z2354⟩,⟨Z3208,(R (R Z7198 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z694,Z4680,Z694,Z694⟩,⟨Z1712,(R (R Z5608 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R Z6495 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R (R Z7348 u94 94) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z980 20),(R Z5104 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1911,(R (R Z5725 u96 96) u106 106),Z1911,Z1911⟩,⟨Z2788,(R (R Z6752 u18 18) u82 82),Z2788,Z2788⟩,⟨Z3665,Z7784,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,Z5134,Z1074,Z1074⟩,⟨(R u104 Z2062 104),(R (R Z5756 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2841 127),(R Z6836 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,(R (R Z3938 u38 38) u102 102),Z300,Z300⟩,⟨Z1298,Z5348,Z1298,Z1298⟩,⟨Z2235,(R Z5842 u106 106),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4537 u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u94 94),(R Z5514 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R (R Z6172 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R (R Z7234 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4819 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,(R (R Z5661 u96 96) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R Z6583 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7657,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),Z5153,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,Z5776,Z2084,Z2084⟩,⟨(R u88 Z2892 88),Z6870,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z364,Z4178,Z364,Z364⟩,⟨(R Z1337 u94 94),(R Z5370 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2263,(R Z5871 u124 124),Z2263,Z2263⟩,⟨Z3097,(R Z7158 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z612 76),Z4588,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1515,Z5545,Z1515,Z1515⟩,⟨(R u104 Z2494 104),(R (R Z6199 u18 18) u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4866 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,Z5681,Z1821,Z1821⟩,⟨(R Z2696 u84 84),Z6660,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3553,(R (R Z7700 u94 94) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5174 u106 106),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2137,(R (R Z5795 u38 38) u102 102),Z2137,Z2137⟩,⟨(R u113 Z2946 113),(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4334 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5387 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2338,(R Z6032 u70 70),Z2338,Z2338⟩,⟨Z3175,(R (R Z7182 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4610 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z5569 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5079 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1854,(R Z5713 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2745 113),(R Z6721 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z7755,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3862,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1265,Z5323,Z1265,Z1265⟩,⟨Z2153,(R (R (R Z5812 u38 38) u102 102) u124 124),Z2153,Z2153⟩,⟨Z2986,(R (R Z6996 u70 70) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z484,Z4454,Z484,Z484⟩,⟨(R u76 Z1423 76),(R Z5413 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2361,Z6132,Z2361,Z2361⟩,⟨Z3215,(R (R Z7215 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4714 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1735 u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2568 113),(R Z6527 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,Z7396,Z3378,Z3378⟩⟩,⟨⟨Z1023,Z5111,Z1023,Z1023⟩,⟨(R Z1920 u102 102),(R (R Z5735 u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2801,(R (R Z6756 u18 18) u82 82),Z2801,Z2801⟩,⟨Z3680,(R Z7833 u108 108),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,Z7841,(R u1 Z5 1)⟩,⟨Z1051,(R (R Z5118 u38 38) u102 102),Z1051,Z1051⟩,⟨(R Z1999 u40 40),(R (R Z5741 u96 96) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2806,(R (R Z6762 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,Z5330,Z1282,Z1282⟩,⟨Z2158,(R Z5817 u106 106),Z2158,Z2158⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7022 u70 70) u108 108),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4480 u38 38) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1456,(R Z5454 u96 96),Z1456,Z1456⟩,⟨Z2371,Z6147,Z2371,Z2371⟩,⟨(R Z3226 u94 94),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4759 u38 38) u102 102),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5636 u106 106) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z7638 u94 94) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1086,Z1086⟩,⟨(R u104 Z2073 104),(R Z5761 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z2852 127),Z6846,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1310 u18 18),(R Z5356 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2241,(R Z5849 u106 106),Z2241,Z2241⟩,⟨(R Z3068 u124 124),(R (R Z7123 u94 94) u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4546 u96 96) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,Z5528,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6184 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7239 u18 18) u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4840 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1801,(R Z5670 u124 124),Z1801,Z1801⟩,⟨Z2647,Z6607,Z2647,Z2647⟩,⟨Z3510,(R Z7678 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2107,Z5783,Z2107,Z2107⟩,⟨(R u88 Z2900 88),(R Z6877 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4266,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,(R Z5375 u106 106),Z1363,Z1363⟩,⟨(R Z2268 u12 12),(R (R Z5963 u18 18) u82 82),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u63 Z3128 63),(R Z7164 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R (R Z4593 u38 38) u102 102) u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1520,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2511 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4873 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1832,(R Z5692 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2706 49),(R Z6675 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z7723 u94 94) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨Z1236,Z5183,Z1236,Z1236⟩,⟨Z2142,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R (R Z6913 u18 18) u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨Z2344,(R Z6056 u70 70),Z2344,Z2344⟩,⟨Z3197,(R (R Z7187 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z676,(R (R Z4620 u38 38) u102 102),Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5594,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7289 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z964 u84 84),(R Z5086 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z6742,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R Z7761 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,(R Z7847 u108 108),(R u1 Z18 1)⟩,⟨Z1058,(R Z5125 u124 124),Z1058,Z1058⟩,⟨(R u104 Z2006 104),(R Z5749 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),Z6819,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3880,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1287,Z5336,Z1287,Z1287⟩,⟨Z2193,Z5827,Z2193,Z2193⟩,⟨(R Z3016 u106 106),(R (R Z7040 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4516 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,Z5465,Z1490,Z1490⟩,⟨Z2390,Z6155,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4786,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5653 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z7642 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z35,Z35⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R Z5144 u96 96),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5769 u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2881 u24 24),(R Z6851 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z4152,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1314 u18 18),(R Z5361 u124 124),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2247,(R Z5858 u124 124),Z2247,Z2247⟩,⟨Z3088,(R Z7132 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u76 Z593 76),(R Z4562 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1508,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1508,Z1508⟩,⟨Z2454,(R (R (R Z6190 u18 18) u82 82) u94 94),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4855 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,(R (R Z5674 u38 38) u102 102),Z1812,Z1812⟩,⟨(R u20 Z2666 20),Z6616,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3517,Z7686,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1171,(R (R Z5162 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2122,(R Z5788 u124 124),Z2122,Z2122⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6882,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,(R (R Z4277 u38 38) u102 102),Z406,Z406⟩,⟨Z1370,(R Z5380 u124 124),Z1370,Z1370⟩,⟨Z2319,Z5999,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7171,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4600 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5557 u38 38) u102 102) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1841 u40 40),(R Z5705 u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2731 113),(R Z6686 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R Z7729 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3848,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1251,(R Z5188 u124 124),Z1251,Z1251⟩,⟨Z2146,(R (R Z5804 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2968,(R (R Z6921 u70 70) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z459,(R (R Z4388 u38 38) u102 102),Z459,Z459⟩,⟨(R u20 Z1399 20),(R Z5400 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2349,(R (R Z6084 u70 70) u108 108),Z2349,Z2349⟩,⟨Z3201,(R (R Z7193 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4658 u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6412,Z2541,Z2541⟩,⟨Z3326,(R Z7296 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z969,Z5098,Z969,Z969⟩,⟨(R Z1894 u38 38),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6748 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3654,Z7767,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R (R Z5129 u38 38) u102 102),Z1070,Z1070⟩,⟨(R u104 Z2013 104),(R (R Z5753 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2834 127),(R Z6830 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨Z1292,Z5342,Z1292,Z1292⟩,⟨Z2229,(R Z5839 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1494 u94 94),(R (R Z5480 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2398 u102 102),Z6168,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3237 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4797 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1787,(R Z5658 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7648,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R (R Z5148 u38 38) u102 102),Z1145,Z1145⟩,⟨(R u104 Z2081 104),(R Z5773 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6860,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,(R Z4164 u106 106),Z349,Z349⟩,⟨Z1330,(R (R Z5366 u96 96) u106 106),Z1330,Z1330⟩,⟨Z2254,Z5865,Z2254,Z2254⟩,⟨Z3094,Z7139,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),Z4575,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1512,(R Z5541 u96 96),Z1512,Z1512⟩,⟨Z2477,(R (R Z6195 u18 18) u82 82),Z2477,Z2477⟩,⟨(R u127 Z3256 127),(R (R Z7248 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4861 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1817,Z1817⟩,⟨Z2685,(R Z6654 u108 108),Z2685,Z2685⟩,⟨Z3539,(R Z7693 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1218 88),Z5171,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),(R (R Z5792 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4282,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1377,(R (R Z5384 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4606 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1622,(R Z5566 u106 106),Z1622,Z1622⟩,⟨(R u113 Z2529 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z7280 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5076,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R (R Z5710 u96 96) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2739 113),Z6700,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3859,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1261,(R Z5192 u124 124),Z1261,Z1261⟩,⟨Z2150,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2150,Z2150⟩,⟨Z2979,(R Z6980 u70 70),Z2979,Z2979⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4434 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1407,(R Z5406 u124 124),Z1407,Z1407⟩,⟨Z2355,Z6112,Z2355,Z2355⟩,⟨Z3209,(R (R Z7199 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4688 u124 124),Z695,Z695⟩,⟨Z1726,(R Z5610 u106 106),Z1726,Z1726⟩,⟨(R u49 Z2546 49),(R Z6503 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z7349 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z990 20),Z5105,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1912,(R Z5731 u96 96),Z1912,Z1912⟩,⟨Z2794,(R (R (R Z6753 u18 18) u82 82) u94 94),Z2794,Z2794⟩,⟨Z3666,(R Z7788 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z5135,Z1075,Z1075⟩,⟨(R u104 Z2063 104),(R (R Z5757 u38 38) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2846 127),Z6839,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4006 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R Z5350 u124 124),Z1300,Z1300⟩,⟨(R Z2236 u108 108),(R Z5843 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4538 u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z5521 u96 96),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6174 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4825,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R Z5662 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7673 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),Z5154,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,(R Z5777 u124 124),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6871,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4182 u124 124),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1338 u82 82),(R (R Z5371 u96 96) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2264 u12 12),(R Z5872 u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3124,Z7159,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4589 u38 38) u102 102),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1516,Z5547,Z1516,Z1516⟩,⟨(R u104 Z2495 104),(R (R Z6200 u18 18) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4868 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R Z5687 u106 106),Z1822,Z1822⟩,⟨(R (R Z2697 u84 84) u124 124),Z6663,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3559,(R Z7702 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5176 u106 106) u124 124),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2138,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4336 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1389,Z1389⟩,⟨Z2339,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2339,Z2339⟩,⟨Z3177,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4612 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R Z5571 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7285 u18 18) u82 82) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u20 Z926 20),(R Z5081 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1856 104),(R Z5714 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2750,(R (R Z6726 u70 70) u108 108),Z2750,Z2750⟩,⟨Z3637,Z7757,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1267,(R Z5325 u124 124),Z1267,Z1267⟩,⟨Z2154,(R (R Z5813 u38 38) u102 102),Z2154,Z2154⟩,⟨Z2989,(R Z6998 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R Z485 u12 12),Z4466,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z5414,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2364,Z6135,Z2364,Z2364⟩,⟨Z3217,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R Z719 u70 70),(R Z4716 u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1736,(R (R Z5621 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2569 113),Z6536,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,Z7426,Z3380,Z3380⟩⟩,⟨⟨Z1025,Z5112,Z1025,Z1025⟩,⟨(R Z1922 u102 102),(R (R (R Z5736 u96 96) u106 106) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2802 u102 102),(R (R Z6758 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3683,(R Z7834 u108 108),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7842,(R u1 Z8 1)⟩,⟨Z1052,(R Z5120 u106 106),Z1052,Z1052⟩,⟨(R Z2001 u40 40),(R Z5743 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6763 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R (R Z5331 u38 38) u102 102),Z1283,Z1283⟩,⟨Z2159,(R Z5819 u106 106),Z2159,Z2159⟩,⟨(R Z3013 u124 124),(R Z7023 u70 70),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4498,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1465,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1465,Z1465⟩,⟨Z2377,Z6148,Z2377,Z2377⟩,⟨(R Z3227 u94 94),(R (R Z7223 u18 18) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4764,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),(R Z5641 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2593 u82 82),(R Z6551 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R Z7639 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z5140 u96 96),Z1096,Z1096⟩,⟨(R u104 Z2074 104),Z5762,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2855,Z6847,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1311,Z5358,Z1311,Z1311⟩,⟨Z2243,(R (R Z5850 u106 106) u124 124),Z2243,Z2243⟩,⟨Z3085,(R Z7127 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4550 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1505,Z5529,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6186 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4845,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z5671,Z1808,Z1808⟩,⟨(R u20 Z2656 20),Z6608,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3512,(R Z7679 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1165 88),(R (R Z5159 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2108,(R Z5784 u124 124),Z2108,Z2108⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6878,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4270 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,Z5376,Z1364,Z1364⟩,⟨Z2295,(R (R Z5964 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z7166 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R (R (R Z4594 u38 38) u102 102) u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5554 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1833,Z5702,Z1833,Z1833⟩,⟨(R u49 Z2707 49),(R Z6676 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7724 u94 94) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3832,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1238,(R Z5185 u124 124),Z1238,Z1238⟩,⟨Z2143,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4385 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5395 u124 124),Z1395,Z1395⟩,⟨Z2345,(R (R Z6059 u70 70) u94 94),Z2345,Z2345⟩,⟨Z3198,(R (R Z7190 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z685,(R Z4649 u106 106),Z685,Z685⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7290 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z965 u84 84),Z5087,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1885,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1885,Z1885⟩,⟨Z2775,(R Z6743 u108 108),Z2775,Z2775⟩,⟨Z3645,(R Z7762 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z7848 u108 108),(R u65 Z19 65)⟩,⟨Z1059,Z5126,Z1059,Z1059⟩,⟨(R u104 Z2007 104),(R (R Z5750 u96 96) u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2820 63),Z6820,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨Z2210,Z5828,Z2210,Z2210⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7041 u18 18) u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R (R Z4517 u38 38) u96 96) u102 102),Z512,Z512⟩,⟨Z1491,Z5469,Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u106 106),Z6156,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4788 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3427,Z7643,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5145 u96 96),Z1129,Z1129⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5770 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6852,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4154 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,Z5362,Z1317,Z1317⟩,⟨Z2248,(R Z5860 u124 124),Z2248,Z2248⟩,⟨Z3091,Z7133,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z594 76),Z4568,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1509,(R (R Z5535 u96 96) u106 106),Z1509,Z1509⟩,⟨Z2467,(R (R (R Z6191 u18 18) u82 82) u94 94),Z2467,Z2467⟩,⟨(R u127 Z3253 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4857 u96 96) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,(R (R Z5675 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u20 Z2667 20),Z6619,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3524,(R Z7688 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1181,Z1181⟩,⟨Z2125,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2125,Z2125⟩,⟨Z2912,(R (R (R Z6884 u18 18) u70 70) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4278 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z5381,Z1371,Z1371⟩,⟨Z2326,Z6000,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4602 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5558 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4887 u106 106) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1843 u40 40),Z5706,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2732 113),(R Z6688 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7731 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3849,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,Z5189,Z1254,Z1254⟩,⟨Z2147,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2147,Z2147⟩,⟨Z2969,(R (R Z6927 u70 70) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z469,Z4410,Z469,Z469⟩,⟨Z1401,(R (R Z5401 u106 106) u124 124),Z1401,Z1401⟩,⟨Z2351,(R (R Z6102 u18 18) u82 82),Z2351,Z2351⟩,⟨Z3202,(R (R Z7196 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z691,(R (R Z4666 u106 106) u124 124),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5605 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6431 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7321 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z978 20),(R Z5100 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1896 u38 38),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6749 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3658,Z7768,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1071,(R Z5131 u106 106),Z1071,Z1071⟩,⟨Z2029,(R (R (R Z5754 u38 38) u102 102) u106 106),Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R (R Z6834 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1294,(R (R Z5343 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2230,(R Z5840 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3036 63),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4522 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),Z5484,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6170 u18 18) u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4815 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,(R Z5659 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z7649,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1150 u24 24),(R Z5150 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5774,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2886,Z6861,Z2886,Z2886⟩⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5368 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2256,(R Z5868 u124 124),Z2256,Z2256⟩,⟨Z3095,(R Z7140 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z605 76),Z4576,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1513,(R (R Z5542 u38 38) u102 102),Z1513,Z1513⟩,⟨(R Z2478 u40 40),(R (R Z6196 u18 18) u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R (R Z7251 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4862,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,(R (R Z5679 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2694 u124 124),(R Z6655 u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3542,(R Z7694 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1224 88),(R Z5172 u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2134 u106 106),(R (R Z5793 u38 38) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z6902 u18 18) u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4298,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,(R (R Z5385 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2330,Z6019,Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4607 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z5567 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5077 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1850 104),(R Z5711 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2743 113),Z6703,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7745,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1262,Z5317,Z1262,Z1262⟩,⟨Z2151,(R (R Z5810 u38 38) u102 102),Z2151,Z2151⟩,⟨Z2981,(R Z6981 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4436 u38 38) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u20 Z1409 20),Z5411,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2358,(R Z6128 u94 94),Z2358,Z2358⟩,⟨Z3211,(R (R Z7200 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z704,Z4694,Z704,Z704⟩,⟨(R Z1733 u38 38),Z5613,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2547 49),(R (R Z6515 u94 94) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,Z7359,Z3372,Z3372⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R Z5106 u38 38) u102 102),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1918 u102 102),(R (R Z5732 u96 96) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2797,(R (R Z6754 u18 18) u82 82),Z2797,Z2797⟩,⟨Z3668,(R Z7789 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5136 u124 124),Z1076,Z1076⟩,⟨(R u104 Z2064 104),(R (R Z5758 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4014 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1301,(R Z5352 u96 96),Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R (R Z5845 u106 106) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7063 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4539 u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1501,Z5522,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6175 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4827 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1798,(R (R Z5663 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7674,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R Z5155 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,Z5778,Z2096,Z2096⟩,⟨(R u104 Z2897 104),Z6873,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4186,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5372 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2265 u12 12),(R (R Z5886 u18 18) u82 82),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3125 63),Z7160,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4590 u38 38) u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1517,Z5548,Z1517,Z1517⟩,⟨(R Z2503 u108 108),(R (R Z6202 u18 18) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7255 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1826,(R Z5689 u106 106),Z1826,Z1826⟩,⟨(R (R Z2698 u84 84) u124 124),Z6667,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3566,(R (R Z7718 u94 94) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5177 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2139,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2139,Z2139⟩,⟨(R u113 Z2952 113),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5389 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2340,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2340,Z2340⟩,⟨Z3194,(R (R Z7184 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5573,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7286 u18 18) u82 82) u108 108),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z943,Z5083,Z943,Z943⟩,⟨(R u104 Z1857 104),(R (R Z5715 u96 96) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,(R Z6728 u70 70),Z2753,Z2753⟩,⟨Z3639,Z7758,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,Z5327,Z1268,Z1268⟩,⟨Z2155,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2155,Z2155⟩,⟨Z2990,(R Z6999 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z486 76),(R Z4470 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,(R Z5415 u124 124),Z1447,Z1447⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨Z3220,(R (R Z7217 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z720 u94 94),Z4754,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1737 u38 38),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2570 113),Z6539,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z7436 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z1044,Z5114,Z1044,Z1044⟩,⟨Z1923,(R (R Z5737 u96 96) u106 106),Z1923,Z1923⟩,⟨(R Z2803 u102 102),(R (R (R Z6759 u18 18) u82 82) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3684,(R Z7835 u108 108),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7843 u108 108),(R u1 Z9 1)⟩,⟨Z1053,Z5122,Z1053,Z1053⟩,⟨(R Z2002 u40 40),(R Z5747 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6791,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,(R Z5333 u106 106),Z1285,Z1285⟩,⟨Z2189,(R (R Z5821 u106 106) u124 124),Z2189,Z2189⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7027 u70 70) u108 108),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z499 76),Z4502,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1470,(R (R Z5457 u96 96) u106 106),Z1470,Z1470⟩,⟨Z2378,(R Z6151 u108 108),Z2378,Z2378⟩,⟨(R Z3228 u94 94),(R (R Z7224 u18 18) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z729 15),Z4765,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1762 u106 106),(R Z5648 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,(R Z6552 u108 108),Z2594,Z2594⟩,⟨Z3399,(R Z7640 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5141 u96 96) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u104 Z2075 104),Z5764,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2859,Z6848,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1312 u18 18),Z5359,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2244,(R (R Z5852 u106 106) u124 124),Z2244,Z2244⟩,⟨Z3086,Z7128,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4554 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z5531,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6187 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R (R Z5672 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2664,(R Z6611 u108 108),Z2664,Z2664⟩,⟨Z3514,(R Z7681 u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5160 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2109,Z5785,Z2109,Z2109⟩,⟨(R u88 Z2903 88),Z6880,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4274,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,Z5378,Z1366,Z1366⟩,⟨Z2300,Z5992,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7167,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5555 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4875 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1834,(R Z5703 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z6679 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z7726 u94 94) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3843,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1247,Z5186,Z1247,Z1247⟩,⟨Z2144,(R (R Z5802 u38 38) u102 102),Z2144,Z2144⟩,⟨Z2961,(R (R (R Z6915 u18 18) u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4386 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),(R Z5397 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2347,(R Z6068 u70 70),Z2347,Z2347⟩,⟨Z3199,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3199,Z3199⟩⟩,⟨⟨Z688,(R Z4650 u106 106),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6275 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,(R (R Z7291 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z966 u84 84),(R Z5091 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1892 u38 38),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),Z6744,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3647,Z7763,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7850,(R u65 Z20 65)⟩,⟨Z1063,(R Z5127 u96 96),Z1063,Z1063⟩,⟨(R u104 Z2009 104),(R Z5751 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2824 63),Z6825,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z259,Z3882,Z259,Z259⟩,⟨Z1289,Z5340,Z1289,Z1289⟩,⟨Z2212,Z5836,Z2212,Z2212⟩,⟨Z3018,(R (R (R Z7042 u18 18) u82 82) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u106 106),Z6159,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4790 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1783,(R Z5655 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6563,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R (R Z5146 u96 96) u124 124),Z1141,Z1141⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5771 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6853,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4156 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1318,(R Z5363 u96 96),Z1318,Z1318⟩,⟨Z2250,(R Z5862 u124 124),Z2250,Z2250⟩,⟨Z3092,Z7134,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z599 76),Z4572,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1510,(R Z5538 u96 96),Z1510,Z1510⟩,⟨Z2470,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2470,Z2470⟩,⟨(R u127 Z3254 127),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4858 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,(R (R Z5676 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2668,Z6623,Z2668,Z2668⟩,⟨Z3528,(R Z7691 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1211 88),(R (R Z5164 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2130 u106 106),(R (R Z5790 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),(R (R Z6896 u70 70) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4279 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5382 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2327,Z6007,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4604 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5559 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4902,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1844 u40 40),(R Z5707 u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2733 113),Z6691,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R Z7736 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3854,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1259,(R Z5190 u124 124),Z1259,Z1259⟩,⟨Z2148,(R (R Z5806 u38 38) u102 102),Z2148,Z2148⟩,⟨Z2977,(R (R Z6977 u70 70) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨(R u20 Z1403 20),(R Z5402 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2352,(R (R Z6103 u18 18) u82 82),Z2352,Z2352⟩,⟨Z3203,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z693,Z4678,Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5606 u96 96) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6432 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z7343 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z979 20),Z5103,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1897,Z1897⟩,⟨Z2781,(R (R Z6751 u18 18) u82 82),Z2781,Z2781⟩,⟨Z3661,(R Z7782 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1072,Z5132,Z1072,Z1072⟩,⟨(R u104 Z2061 104),(R (R Z5755 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2840 127),(R Z6835 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3886,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1295,(R Z5345 u106 106),Z1295,Z1295⟩,⟨Z2231,(R (R Z5841 u106 106) u124 124),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4530 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1496 u94 94),(R Z5510 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6171 u18 18) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4817 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5660 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7651,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),Z5151,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨(R u88 Z2889 88),(R Z6869 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z354,Z4174,Z354,Z354⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5369 u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2259,(R Z5869 u124 124),Z2259,Z2259⟩,⟨Z3096,Z7142,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z608 76),(R Z4584 u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1514,(R Z5544 u106 106),Z1514,Z1514⟩,⟨(R Z2479 u40 40),(R (R Z6198 u18 18) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3258 127),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4864,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1820,(R Z5680 u106 106),Z1820,Z1820⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6656 u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3543,(R Z7696 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5173 u106 106),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2135,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4310,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,(R (R Z5386 u38 38) u102 102),Z1387,Z1387⟩,⟨Z2331,Z6023,Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4608 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R Z5568 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7283 u18 18) u82 82) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z917,Z5078,Z917,Z917⟩,⟨(R u104 Z1851 104),(R Z5712 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2744 113),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7754 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1264,(R Z5320 u106 106),Z1264,Z1264⟩,⟨Z2152,(R (R Z5811 u38 38) u102 102),Z2152,Z2152⟩,⟨Z2984,(R Z6992 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),Z4450,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u20 Z1412 20),Z5412,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2360,Z6131,Z2360,Z2360⟩,⟨Z3214,(R (R Z7201 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z710,Z4710,Z710,Z710⟩,⟨(R Z1734 u38 38),(R Z5615 u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6519 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z7361,Z3375,Z3375⟩⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5108 u106 106),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z1919 u102 102),(R (R Z5734 u96 96) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6755 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3670,Z7791,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3732,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z5137,Z1084,Z1084⟩,⟨(R u104 Z2065 104),(R (R (R Z5759 u38 38) u102 102) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2849 127),(R Z6843 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4016 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,Z5353,Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R Z5847 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7118 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4542 u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,(R (R Z5523 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6176 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3245 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4834,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1799,(R Z5665 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3764,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1159 88),Z5156,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2104,Z5779,Z2104,Z2104⟩,⟨(R u88 Z2898 88),(R Z6875 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4258,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5373 u38 38) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2266 u12 12),Z5960,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3126 63),Z7162,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4591 u38 38) u102 102),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1518,Z5550,Z1518,Z1518⟩,⟨(R u49 Z2509 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4870 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1827,(R Z5690 u106 106),Z1827,Z1827⟩,⟨(R (R Z2699 u84 84) u124 124),Z6670,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3572,(R Z7719 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5179,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2140,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R (R (R Z6911 u18 18) u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z5390 u106 106),Z1392,Z1392⟩,⟨Z2342,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2342,Z2342⟩,⟨Z3195,(R (R Z7185 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z669,(R (R (R Z4616 u38 38) u102 102) u124 124),Z669,Z669⟩,⟨Z1659,Z5583,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R (R Z6228 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7287 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z960,Z5084,Z960,Z960⟩,⟨(R u104 Z1863 104),(R Z5716 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2764,(R (R Z6731 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3641,(R Z7759 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5328,Z1273,Z1273⟩,⟨Z2156,(R (R Z5815 u38 38) u102 102),Z2156,Z2156⟩,⟨Z2998,(R (R Z7004 u70 70) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z488 76),Z4476,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1452,(R Z5417 u124 124),Z1452,Z1452⟩,⟨(R Z2369 u38 38),Z6139,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R (R Z7218 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4756,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1754,(R (R Z5624 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2572 113),Z6540,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,(R Z7624 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z1046,(R Z5116 u96 96),Z1046,Z1046⟩,⟨Z1977,(R Z5739 u96 96),Z1977,Z1977⟩,⟨(R Z2804 u102 102),(R (R Z6760 u18 18) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3686,(R Z7836 u108 108),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30697 ok30697)
