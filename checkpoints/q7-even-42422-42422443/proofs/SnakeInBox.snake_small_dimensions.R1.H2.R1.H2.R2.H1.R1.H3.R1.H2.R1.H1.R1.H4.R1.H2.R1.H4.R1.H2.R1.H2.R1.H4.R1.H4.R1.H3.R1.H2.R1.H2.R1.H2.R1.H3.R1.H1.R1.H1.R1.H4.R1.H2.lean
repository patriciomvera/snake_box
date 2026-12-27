import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 7748515314347014651954) (lf 57349)) (node (lf 417827) (lf 1080977167783411736) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 990873288056496148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 1098955282677366796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 756683911430455428) (lf 13087211544) (lf 8117513257211776352326) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 100067235512366) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 115461539381296) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 1062930883168043028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170764) (lf 1008923975214694486) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136297) (lf 8043645207327418089526) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1098997064119607384) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 972867685371478052) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 927820696129224720) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 115461539487826) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 891787497708126216) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 972870983906361386) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3228021) (lf 972885277557686328) (lf 1597575)) (node (lf 56628540137479) (lf 8264898035527627112476) (lf 56628540137479) (lf 56628540137479)) (node (lf 925713) (lf 909817291058266148) (lf 925713) (lf 925713)) (node (lf 16309182643) (lf 8117459182130410602508) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 11274838056) (lf 9002984000946279481426) (lf 13624270987)) (node (lf 62125695639569) (lf 138550679928886) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769431) (lf 108864469516344) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245805) (lf 7453331363877431509012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 819734300642705424) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 9298239979323086733370) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 9002641686692668473352) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 7231970443788607258660) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730829) (lf 819740897712504856) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 891817738707189768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 7748515291257270468616) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 97860293378096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1062964968028782648) (lf 10000343173)) (node (lf 1384489) (lf 8855301932278463594524) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 882810541465698342) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 15033983072) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 131955220676686) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 909834883244310596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872510601273245884) (lf 8117459186528457113620) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1220741) (lf 7600815242275805528080) (lf 1220741) (lf 1220741)) (node (lf 139100906021021) (lf 1135012667536113728) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 6936714436824497684488) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7969939285930133831716) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 12885426200) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 666609717040283660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 8707854069482969071624) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 882808885621522480) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 7748524331441874059332) (lf 11208302727)) (node (lf 92919873962120) (lf 11275272232) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564237461) (lf 882798991828877354) (lf 14564237461) (lf 14564237461)) (node (lf 13872528070710259286072) (lf 765693304271880212) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 134152365310100) (lf 138554572243056) (lf 134152365310100) (lf 134152365310100)) (node (lf 139103322218715) (lf 972886377539240006) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 9003001981259928535060) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210772) (lf 783705508053106704) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788228421268288241696) (lf 8265123247394833252438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 801715503818473480) (lf 2007269) (lf 2007269)) (node (lf 3506473) (lf 846767993437749286) (lf 3506473) (lf 3506473))) (node (node (lf 2214797329) (lf 981884780365135896) (lf 2214797329) (lf 2214797329)) (node (lf 14832672909) (lf 1098983321835044876) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 8707529812508821061644) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 1098987168514752560) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3260771) (lf 9002983983354093436978) (lf 90119)) (node (lf 1466531) (lf 1008923970718318616) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 860278799299035172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 891789696731381772) (lf 7852679219) (lf 7852679219))) (node (node (lf 92368641532038) (lf 878297595318222876) (lf 8707836089169320017990) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 117659421818926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 129755190755376) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 9002812830075578630164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1543675923) (lf 1008926174237950042) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 9298023804341949300790) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 801730897383931940) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 8855401004873196158992) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613957) (lf 860277697908342792) (lf 1613957) (lf 1613957)) (node (lf 16175128745) (lf 990866690986672136) (lf 16175128745) (lf 16175128745)) (node (lf 3359035) (lf 972870983906426922) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3252619) (lf 909835981346619448) (lf 1089541)) (node (lf 100617059377319) (lf 105563585773596) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668972421186) (lf 972867685841567780) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681444) (lf 8707809035685718540300) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7453250302387237781643) (lf 12215148598) (lf 9003074076237361938520) (lf 7453250302387237781643)) (node (lf 11216124835161333628944) (lf 131953878499386) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 66526426882073) (lf 120959097602104) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 8707709960891962720276) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 79172890460176) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 8265069192104676802624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 666607515399782408) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 7748515306650433257508) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939724) (lf 1008892084880637976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 729159) (lf 945830694914506760) (lf 729159) (lf 729159)) (node (lf 16846266603) (lf 7969885227341442498568) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 990889780730806320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 1098997064119550008) (lf 11074117765)) (node (lf 31339370061863) (lf 8265123215508996046876) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443449555) (lf 945860936248999974) (lf 16443449555) (lf 16443449555)) (node (lf 16577880279) (lf 8117306064141126238228) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 16107724912) (lf 3154255887) (lf 3154255887)) (node (lf 12685041813) (lf 123159664394326) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 972885284470063172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 7969903248337021779988) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 95667175669776) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 963883578008715342) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 7748371176069194350600) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 9002983975657512042532) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 15033171992) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 860280996711710732) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 6124985642184786214924) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211601) (lf 1062952873400696880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 107214061027352) (lf 7969903274725300846660) (lf 11208417415)) (node (lf 102816082649227) (lf 819747499211669544) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482261) (lf 1004423674591936554) (lf 16443482261) (lf 16443482261)) (node (lf 8389615707) (lf 7969759133148945661972) (lf 8389615707) (lf 8389615707))) (node (node (lf 26939175854093) (lf 927848738104918074) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 9297996778346138517550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 1098987168514957382) (lf 1843421) (lf 1843421)) (node (lf 9445859000902036996286) (lf 7231871364596804927524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 7084387473004291375120) (lf 6107144219) (lf 6107144219)) (node (lf 106115624304800) (lf 8855446079352376918102) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 891787497708060680) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 972868784883171366) (lf 3359023) (lf 3359023))) (node (node (lf 6509830161) (lf 864793387331960856) (lf 6509830161) (lf 6509830161)) (node (lf 120959836651660) (lf 860278798225293332) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 7305649320498383061004) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 972892974139195440) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 909830483788398648) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1135026961187029016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 794703) (lf 105014366765092) (lf 794703) (lf 794703)) (node (lf 16577896691) (lf 990868890009927692) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 9003074066341757288518) (lf 2885787659)) (node (lf 35737416622121) (lf 11677925422) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116066455) (lf 860290894866645042) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 909808493555810324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570256915) (lf 1080987068958376032) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487979) (lf 8265123229802647207990) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321753) (lf 6051162634893771505672) (lf 6510321753) (lf 6510321753)) (node (lf 3285391) (lf 882795691481956388) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 9298140877041540218896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5839052807) (lf 860280996443275272) (lf 5839052807) (lf 5839052807)) (node (lf 131956832239784) (lf 7305757404690416893960) (lf 131956832239784) (lf 131956832239784)) (node (lf 3309885) (lf 7969876238833885413418) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 1062958370958917688) (lf 4630585349)) (node (lf 127005875314855) (lf 123155772080156) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 1062939679261450276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1675407239156768868) (lf 9003074034455920082956) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1206980094371930122) (lf 13087752250) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11289920815357025861650) (lf 117660629778496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 945860937725395004) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 7748515297854340235284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1243006692703223812) (lf 7084252365015470014480) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738222026781) (lf 8043744292016778559552) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 7969660047360073564168) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 9002893903664964468772) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 819747494782369816) (lf 221207) (lf 221207)) (node (lf 565257) (lf 990896930509520904) (lf 565257) (lf 565257)) (node (lf 16040943787) (lf 7969903241739952013320) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 107756703383600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 7305793462074738245692) (lf 13221798021)) (node (lf 26940786647049) (lf 95668786282536) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832787605) (lf 1004423674323501094) (lf 14832787605) (lf 14832787605)) (node (lf 16577650871) (lf 747678905762365460) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 16913031292) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 123159932829786) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 1004423676336767044) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 7969939277134040809492) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 113259361976336) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 981897976518230094) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 91263223595046) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 819750793317302296) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 860290892316508172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 666609714423037964) (lf 16175177957) (lf 16175177957)) (node (lf 3342673) (lf 972885277557686320) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 105564055535640) (lf 8117540277710028996676) (lf 1122313)) (node (lf 1053937981793255562) (lf 7896134297435675148328) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269854691476) (lf 4228317232) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980599019) (lf 81367618945044) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214731789) (lf 107214866939962) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 1008901982096457774) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 1098989367538212938) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 7231889378995314442276) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 8265006115321614434320) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 8855446081551400173658) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 990866690986606600) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 7969903258232626429990) (lf 3326257) (lf 3326257))) (node (node (lf 15100813469) (lf 981890277923356696) (lf 15100813469) (lf 15100813469)) (node (lf 129757137633420) (lf 846758098034458644) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911023) (lf 747674507715854348) (lf 16040911023) (lf 16040911023)) (node (lf 3277149) (lf 1062968266563715120) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1062952873400696888) (lf 1597573)) (node (lf 15369314469) (lf 131949449314328) (lf 15369314469) (lf 15369314469)) (node (lf 6510206993) (lf 891802890870972452) (lf 6510206993) (lf 6510206993)) (node (lf 16577880275) (lf 7969840193544191967244) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 107212853674012) (lf 9002983996548232970314) (lf 10403029131)) (node (lf 62126769446959) (lf 113261912113206) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 1098976173398679602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 1062930883168108564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013707411) (lf 138551552344184) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 8855301948771138011194) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714764448) (lf 7748263089678137262088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 972867685371543588) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 1080943083460100112) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575865442498) (lf 105012487716872) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 8117414143935113560072) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 9002902914162754109482) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1062960569982206008) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 7084369465202851627036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16309248211) (lf 105014500917286) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 6567779561946705330196) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940491) (lf 13826023502) (lf 9731940491) (lf 9731940491)) (node (lf 12550824083) (lf 12885884992) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 1098981670956818492) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 9002893894868871446548) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312403) (lf 702640714760290320) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656265465884) (lf 8855446067257749012544) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 8117459195324550135844) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 92367030124568) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1062924286098661384) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 9002956938666584981512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 118753161838640) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 8117513251714218213436) (lf 4764803079)) (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832836805) (lf 860285396771553322) (lf 14832836805) (lf 14832836805)) (node (lf 13872528070710259515480) (lf 7969741118750436147220) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 16443023509) (lf 131956428636256) (lf 16443023509) (lf 16443023509)) (node (lf 1567320846287716380) (lf 1098986074036666436) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056439) (lf 8117540251321749930004) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 9298167932724164952142) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 8117315064743311228936) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 990883183661023270) (lf 3227943) (lf 3227943))) (node (node (lf 2214830105) (lf 95665565057048) (lf 2214830105) (lf 2214830105)) (node (lf 15906611403) (lf 945860934504169484) (lf 15906611403) (lf 15906611403)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 945864778902454320) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751668233) (lf 119859854393368) (lf 7748542346939895201862) (lf 2751668233)) (node (lf 26941189349415) (lf 8265105207707556298792) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 107758515421232) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 909808493555744788) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 981897979403911246) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558569) (lf 8043618185729653817398) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 1098993770618060882) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 90163711967268) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 7896134284241535614992) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1080987063925211232) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 8117369107938839773192) (lf 1958119) (lf 1958119)) (node (lf 3277107) (lf 9002983976757023670310) (lf 3277107) (lf 3277107))) (node (node (lf 1008911880453062800) (lf 1135012667535654936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5302214671) (lf 891817739512496148) (lf 5302214671) (lf 5302214671)) (node (lf 7584210993) (lf 945832893065068556) (lf 7584210993) (lf 7584210993)) (node (lf 3375457) (lf 1099008059235991600) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 7969876243231931924530) (lf 90117)) (node (lf 1351843) (lf 113257751363608) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 1004423673115541524) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 9002812825677532119052) (lf 1990771) (lf 1990771))) (node (node (lf 79174032212100) (lf 138551552344088) (lf 8707809067571555745862) (lf 79174032212100)) (node (lf 96218744414351) (lf 102266258800686) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 115455096930352) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 1098959680723877908) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170760) (lf 1008923977362178134) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136281) (lf 8265006136212335362102) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1062970465587028060) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 990882084149395492) (lf 17249050817) (lf 17249050817))) (node (node (lf 15944730714125) (lf 9298086833846011674640) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 860264503768612872) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 909801896486043656) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 9002812842170206535722) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3277173) (lf 990899676335603768) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 95667980976156) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7584096273) (lf 945860936114782244) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 9002902897670079692812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 11678277678) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 62126769446929) (lf 105565599039546) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348761) (lf 115461539381304) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245757) (lf 7748479269057321205780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161240211) (lf 864770297587499024) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1135009369001230394) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 6051198663690790535176) (lf 876645) (lf 876645)) (node (lf 3260685) (lf 8707709969688055742500) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 837755296490422296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581701) (lf 1004411577682149384) (lf 581701) (lf 581701)) (node (lf 7181262891) (lf 7969876220142187741192) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 882803388063301680) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1098993765584617528) (lf 11074084997)) (node (lf 26940786663461) (lf 864776898415689756) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 882796792805621798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 16107044899) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 13825409102) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 1004413780731969604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 8707754996888236507156) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 8264898028930557345808) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 8043744299713359953998) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 7231862342004387381256) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 8707809048879858073636) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 13825064984) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 860277698176778252) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 9003001974662858768392) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 891816085010481200) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355786375) (lf 107212852920344) (lf 7969885260326791331908) (lf 13355786375)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (node (lf 16443449493) (lf 945860936517435434) (lf 16443449493) (lf 16443449493)) (node (lf 13872528070710125068344) (lf 6936741465019331723284) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13892968591) (lf 100066497855542) (lf 13892968591) (lf 13892968591)) (node (lf 134153036398740) (lf 16912449656) (lf 134153036398740) (lf 134153036398740)) (node (lf 1810651) (lf 1004421477447696454) (lf 1810651) (lf 1810651)) (node (lf 2023615) (lf 9003074038853966594068) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210760) (lf 7084369458605781860368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288176160) (lf 8855419057754612645974) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876165) (lf 74770549178376) (lf 1876165) (lf 1876165)) (node (lf 3162411) (lf 882796790993584166) (lf 3162411) (lf 3162411))) (node (node (lf 4362346521) (lf 1008906378532012056) (lf 4362346521) (lf 4362346521)) (node (lf 15906414733) (lf 1098955282677751820) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 9002677717688710758412) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 972888576092618800) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 9003001997752602951730) (lf 155655)) (node (lf 1351717) (lf 1080981565829988376) (lf 1351717) (lf 1351717)) (node (lf 1071978770998050958) (lf 860280998322323492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896979) (lf 909804095509299212) (lf 7986896979) (lf 7986896979))) (node (node (lf 92368641532036) (lf 878301993364799516) (lf 9002983994349209714758) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 119858445107246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 134153237332016) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558125) (lf 846758097833099284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1812111379) (lf 1008926176385433690) (lf 1812111379) (lf 1812111379)) (node (lf 66524279021593) (lf 8265069186607118663734) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1099008064269221996) (lf 1827031) (lf 1827031)) (node (lf 1157563658807279808) (lf 7231925407792333471780) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 51129237020685) (lf 9298122862643030704144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 738665112055087112) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 1062924286098341896) (lf 16175112361) (lf 16175112361)) (node (lf 3391803) (lf 990885382684344362) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3375481) (lf 945864778902454328) (lf 872488965)) (node (lf 96218610196615) (lf 113260167282716) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470404365078690807826) (lf 990896932388569124) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 8117540246923703418892) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155085) (lf 12214362166) (lf 9003074078436385194076) (lf 1155085)) (node (lf 1466419) (lf 12483231802) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 129755190755384) (lf 8120967257) (lf 8120967257)) (node (lf 141304224719037) (lf 9002857866071852417044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15944596496403) (lf 1134986279256260624) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150619963546) (lf 8855365002464456196160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 3195157) (lf 7969876235535350530084) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 85769960259608) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581641) (lf 972882532000006152) (lf 581641) (lf 581641)) (node (lf 15906726091) (lf 8707754990291166740488) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1062947375842476080) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 123158389325859) (lf 1062970465587003448) (lf 13221601413)) (node (lf 26940786663433) (lf 1008892086491807772) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564352149) (lf 972882534013272102) (lf 14564352149) (lf 14564352149)) (node (lf 16577880247) (lf 8707601874500905631764) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 1335416) (lf 5301739535) (lf 5301739535)) (node (lf 16443220147) (lf 131955757547606) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 972885278027612228) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 8117477200926966628372) (lf 974943) (lf 974943))) (node (node (lf 12282159251) (lf 100065222246416) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730652) (lf 9298122896727891165262) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 8707854084876131860516) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 16107044888) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 105012756086796) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 6272559594774731063308) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244369) (lf 1098981670956531760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 100066497314840) (lf 7969939303522319876164) (lf 13355901063)) (node (lf 129205167055019) (lf 7600923341861002149928) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443285653) (lf 1062954526829281322) (lf 16443285653) (lf 16443285653)) (node (lf 8389615675) (lf 8117333085738890510356) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973581) (lf 963877535123947578) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 864786794020339758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 972888576092618815) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 7969741127546529169444) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 9297996761853464100880) (lf 6107389979) (lf 6107389979)) (node (lf 140750441922748) (lf 1080981566367072342) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 909801896485978120) (lf 15906676901) (lf 15906676901)) (node (lf 3178801) (lf 1062940778772758566) (lf 3178801) (lf 3178801))) (node (node (lf 6510092321) (lf 1135009369000722456) (lf 6510092321) (lf 6510092321)) (node (lf 129755929673868) (lf 860280997248581652) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 7748371178268217606156) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 1062964968028782640) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 945859281344233528) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1080987063388209176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 925775) (lf 860290893927120932) (lf 925775) (lf 925775)) (node (lf 16846332147) (lf 1062926485121597452) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 7969939306820854759498) (lf 5033271307)) (node (lf 26941189333009) (lf 138550143057966) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061571270) (lf 882810542271004722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 945837291111645204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 123158389522528) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 8855446061760190873654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 630578717843881992) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 891802890870915108) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 8855446040869469945872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 105012487651336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15436906664) (lf 7453331357280361742344) (lf 15436906664) (lf 15436906664)) (node (lf 3350935) (lf 8117450191423830261802) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1098987168514752568) (lf 1409392645)) (node (lf 100617059360903) (lf 131951865233436) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698602707) (lf 1098983323445657636) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 6125057704176870785044) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 12886237248) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12550856883) (lf 119859653066816) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 990896933999181884) (lf 15101272279) (lf 15101272279)) (node (lf 139104664527037) (lf 7969876226739257507860) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1243008891726479364) (lf 8043483056850111528976) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723839311931) (lf 8265105220901695832128) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 8117233999950018412552) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 7453376408669798318116) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 864783491727163416) (lf 221199) (lf 221199)) (node (lf 5973254153) (lf 990866691188293640) (lf 5973254153) (lf 5973254153)) (node (lf 16846250187) (lf 8707773004689676255240) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 108856349229104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7969876248729490063420) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443400389) (lf 1062954526560845862) (lf 16443400389) (lf 16443400389)) (node (lf 66528440393785) (lf 6936723450620822208532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731956875) (lf 878301994572759086) (lf 9731956875) (lf 9731956875)) (node (lf 12684927125) (lf 131956025983066) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057693) (lf 1062957277017636932) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 8117513229723985657876) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 117657408552976) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 9298140911126400680014) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 747672308155727880) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 882796790993518630) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 864786790262095896) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 882810539720867852) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 6936642381429482881036) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 990899676335603760) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666230281) (lf 107215269134360) (lf 8707836088069808390212) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 8265069178910537269288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1098997070428668052) (lf 12818251824) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980599003) (lf 846758097833033748) (lf 16980599003) (lf 16980599003))) (node (node (lf 3288473613) (lf 1135014320964337722) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 1080959576134516782) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218653) (lf 972892974609006674) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 7969759141945038684196) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 8855301925681393827856) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1008926171352268890) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1062924286098276360) (lf 7449927751) (lf 7449927751)) (node (lf 3162419) (lf 8707809049979369701414) (lf 3162419) (lf 3162419))) (node (node (lf 12953329809) (lf 1008911876090232856) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 860290892853379092) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 76969572433932) (lf 16040714415) (lf 16040714415)) (node (lf 3293533) (lf 1098997064119550000) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1098981670956531768) (lf 1138823)) (node (lf 1026913085091496068) (lf 1135039055815114776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583948817) (lf 891817740586237988) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 7969876222341210996748) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 1135014318951071772) (lf 9003002010946742485066) (lf 11476770955)) (node (lf 62125695688721) (lf 123157516910646) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 105015977410616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 1098959680723943444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 864793391090106426) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005191840) (lf 7969624018563054534664) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 990882084149461028) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 9298239956233342550032) (lf 88521223348365) (lf 88521223348365)) (node (lf 963883583311200390) (lf 860290892048072712) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 8707709954294892953608) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 8117540263416377835562) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1098989367538040888) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 8855274910680699322396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 860285396503117862) (lf 14698569875) (lf 14698569875)) (node (lf 2072821) (lf 738671706507608084) (lf 2072821) (lf 2072821))) (node (node (lf 10537246859) (lf 14362894422) (lf 10537246859) (lf 10537246859)) (node (lf 16308986035) (lf 138551351017536) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 891820491177246788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 7453376399873705295892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220755) (lf 9297861653864642740240) (lf 1220755) (lf 1220755)) (node (lf 12953559227) (lf 1008911877701107776) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8707755005684329529380) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 11677319192) (lf 1319063) (lf 1319063)) (node (lf 58829979607051) (lf 1098983321566609416) (lf 58829979607051) (lf 58829979607051)) (node (lf 1941613) (lf 8117540244724680163336) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 120952453529648) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 8117540273311982485564) (lf 4765048839)) (node (lf 11342766245) (lf 117659019165736) (lf 11342766245) (lf 11342766245)) (node (lf 16443482329) (lf 105014769418282) (lf 16443482329) (lf 16443482329)) (node (lf 13872528070710259515448) (lf 8117315071340380995604) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 103366039732372) (lf 15033368672) (lf 103366039732372) (lf 103366039732372)) (node (lf 1567320846489067548) (lf 1098986069003329604) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056431) (lf 8707836061681529323540) (lf 2056431) (lf 2056431))) (node (node (lf 48929945329673) (lf 9664659472) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 1080977168320561230) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 9002758780282980319240) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 1062940778772693030) (lf 3260711) (lf 3260711))) (node (node (lf 2214830097) (lf 1135002771930857496) (lf 2214830097) (lf 2214830097)) (node (lf 14832722061) (lf 945832893937762316) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 7748299120674179547148) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 972886377069330480) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79790579942186610048679940) (lf 123158389325848) (lf 7969903275824812474438) (lf 79790579942186610048679940)) (node (lf 26941189316623) (lf 8265123222106065813544) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 122608700391472) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 945837291111579668) (lf 16846250203) (lf 16846250203))) (node (node (lf 720655664502898824) (lf 1008919577168183374) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558553) (lf 837769594302578742) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 1098993765584724050) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 882795691481890852) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 8043708236831480463376) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 9298240000213807661152) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 9002812823478508863496) (lf 2023655) (lf 2023655)) (node (lf 3309875) (lf 9003074048749571244070) (lf 3309875) (lf 3309875))) (node (node (lf 303139) (lf 963883575726948376) (lf 303139) (lf 303139)) (node (lf 7449731143) (lf 909808493555867668) (lf 7449731143) (lf 7449731143)) (node (lf 7584194609) (lf 972854491231944716) (lf 7584194609) (lf 7584194609)) (node (lf 3408225) (lf 846774590507515954) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 9002893911361545863218) (lf 155653)) (node (lf 1368227) (lf 1135020364117164056) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 1098983322371915796) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 846753699786588172) (lf 8255348851) (lf 8255348851))) (node (node (lf 756683911430455428) (lf 10940022812) (lf 9002956972751445442630) (lf 756683911430455428)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 120959097602096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 7969795161945964691476) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87970662154376) (lf 117660831383638) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953443865) (lf 8855301946572114755638) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 1062972122370768988) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 1062939679261065252) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537051025429) (lf 8043744265628499492880) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 860268901815189512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 945830694041878536) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 846770192461004842) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3309941) (lf 1062957271447273528) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271053890732048) (lf 945846088077295652) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 2007157) (lf 7969903243938975268876) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 13087653934) (lf 8707854113463434182744) (lf 13624369291)) (node (lf 11215908654132681310224) (lf 113262180548666) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901719) (lf 118760074313784) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180253) (lf 7969840197942238478356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 1008885487810838544) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 7896134310629814681664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 6124985639985762959368) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 7305793448880598712356) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 864776894657298456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973270597) (lf 909832137216704520) (lf 5973270597) (lf 5973270597)) (node (lf 109412288176133265261412394) (lf 8707745983091911983112) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195205) (lf 891810587452260400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 990910671452045368) (lf 13221568645)) (node (lf 31338833174565) (lf 8043708243428550230044) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832836819) (lf 891817740720455718) (lf 14832836819) (lf 14832836819)) (node (lf 7986798647) (lf 7748371182666264117268) (lf 7986798647) (lf 7986798647))) (node (node (lf 702640716170477700) (lf 16107462768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 138552290541646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 945863680263340100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 9002902902068126203924) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 756683910288834576) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 8265105228598277226574) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 7305649318299359805448) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8117540260117842952228) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 14362001432) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 738667311078342668) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 9003074032256896827400) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539279) (lf 972880879511109680) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208351879) (lf 1335320) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 8264925063722461151272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482309) (lf 972882534281707562) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 7231889370199221420052) (lf 2056315) (lf 2056315))) (node (node (lf 7600842263877932630150) (lf 107214598504502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 747687701318516772) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 8855256889685120040976) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 981902374564741206) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876133) (lf 846751500763267080) (lf 1876133) (lf 1876133)) (node (lf 3195179) (lf 891803990382542886) (lf 3195179) (lf 3195179))) (node (node (lf 6509830169) (lf 1080963973643681816) (lf 6509830169) (lf 6509830169)) (node (lf 15906611341) (lf 860277698713649172) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 738667307924226060) (lf 16175194343) (lf 16175194343)) (node (lf 3539287) (lf 1062960569982206000) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 9003074055346641010738) (lf 155659)) (node (lf 1315073083908046852) (lf 1008926169741606936) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978770998018190) (lf 105014366699556) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 945832893065134092) (lf 8255332403) (lf 8255332403))) (node (node (lf 1138699) (lf 878304192388087836) (lf 8707854103567829532742) (lf 1138699)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 134148203995184) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558109) (lf 882786895388934164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3422724115) (lf 119859854639194) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 8855364996966898057270) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827023) (lf 1099008059235991647) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 7969795170742057713700) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 8265123208911926280208) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839118407) (lf 860278797419986952) (lf 5839118407) (lf 5839118407)) (node (lf 16108011748) (lf 1098953083654176776) (lf 16108011748) (lf 16108011748)) (node (lf 3440955) (lf 1062942977796014122) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 972886377069330488) (lf 1409359877)) (node (lf 127005338443943) (lf 117658213859356) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512451469747699730) (lf 1004423674189283364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675405039932162148) (lf 8707836057283482812428) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9887580933094851559428) (lf 13087719478) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357227327522) (lf 138550948364346) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510288921) (lf 134153237332024) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653533) (lf 7305793440084505690132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944596496389) (lf 85771570872336) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227823600260169882) (lf 927847084408291392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 7231790284410349322248) (lf 942187) (lf 942187)) (node (lf 3227925) (lf 8117450188125295378468) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615890572) (lf 1134992876326060056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973270537) (lf 972852292678778888) (lf 5973270537) (lf 5973270537)) (node (lf 15906726059) (lf 9002902895471056437256) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1098976173398310960) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 13087211555) (lf 1098999263142838328) (lf 11074183301)) (node (lf 31338833174537) (lf 9298239962830412316700) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832787653) (lf 1004421475300212774) (lf 14832787653) (lf 14832787653)) (node (lf 16577781975) (lf 9002749779680795328532) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 1597560) (lf 5301723147) (lf 5301723147)) (node (lf 12013838485) (lf 14362280022) (lf 12013838485) (lf 12013838485)) (node (lf 68725987057755) (lf 990899682979577924) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 8707773011286746021908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 102264245534736) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 8265123242996786741326) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 8117306057544056471560) (lf 1597603) (lf 1597603)) (node (lf 3227941) (lf 9003074047650059616292) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 983064) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 860285394758287372) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 666609713886167052) (lf 16175177963) (lf 16175177963)) (node (lf 3260753) (lf 891820483057057840) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13356032135) (lf 107214597963800) (lf 8707809066472044118084) (lf 13356032135)) (node (lf 837765199679471754) (lf 8265006128515753967656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098999269854691524) (lf 1098983323848310826) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8255135803) (lf 8707628896098669903892) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 981891933633462330) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 8265105211006091182126) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 972888576562495562) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 8707610890496253411364) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 7600923328666862616592) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 9298239994716249522262) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547845) (lf 945830694041813000) (lf 16443547845) (lf 16443547845)) (node (lf 3211569) (lf 7969876236634862157862) (lf 3211569) (lf 3211569))) (node (node (lf 10805813393) (lf 927847081589604376) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682572) (lf 105013292957716) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 7969732107153134878732) (lf 16040943791) (lf 16040943791)) (node (lf 3178845) (lf 1098993765584617520) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 972880879511109688) (lf 1204357)) (node (lf 1315106069256880132) (lf 123153356161048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 647185) (lf 882810541331480612) (lf 647185) (lf 647185)) (node (lf 16443662547) (lf 1098955282677432332) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 1008913529384468508) (lf 8117540281008563880010) (lf 5033517067)) (node (lf 62125695688745) (lf 102266795671606) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 1004423675128807474) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 972858889278521364) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 1135030264486920288) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 1008906380142968886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474265) (lf 630578718380752904) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 909817289648832548) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1008885489422041104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108011688) (lf 7748479262460251439112) (lf 16108011688) (lf 16108011688)) (node (lf 3375425) (lf 9002893906963499352106) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 972888576092618808) (lf 2483134469)) (node (lf 127005875364007) (lf 10469965852) (lf 127005875364007) (lf 127005875364007)) (node (lf 16309215443) (lf 1098968476817285156) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 6272631656766815633428) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094371930116) (lf 13087801408) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 15034163414) (lf 1062954528037240892) (lf 15034163414) (lf 15034163414)) (node (lf 139104127525053) (lf 8117450179329202356244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1243008891927830532) (lf 8264843985735028801552) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723570860061) (lf 963875881427320896) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 8707529810309797806088) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 7748524313849688014884) (lf 3375385) (lf 3375385))) (node (node (lf 778263) (lf 927833887449874456) (lf 778263) (lf 778263)) (node (lf 729097) (lf 1004423672310235144) (lf 729097) (lf 729097)) (node (lf 16846250155) (lf 9002920909869565952008) (lf 16846250155) (lf 16846250155)) (node (lf 3424585) (lf 111055640920112) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 878297594512916496) (lf 8117450201319434911804) (lf 1105927)) (node (lf 31339370061833) (lf 102265856147496) (lf 31339370061833) (lf 31339370061833)) (node (lf 14161584277) (lf 1098983323579875366) (lf 14161584277) (lf 14161584277)) (node (lf 70926621122617) (lf 7453232284685629177876) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731956871) (lf 878304193596047406) (lf 9731956871) (lf 9731956871)) (node (lf 16443220133) (lf 14630715482) (lf 16443220133) (lf 16443220133)) (node (lf 1567320846489067610) (lf 1062957271447494724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105567) (lf 8707809040083765051412) (lf 2105567) (lf 2105567))) (node (node (lf 31337759301653) (lf 119856431841296) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 8855446074954330406990) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 747672308692598792) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 891803990382477350) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 963865983540641816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463941) (lf 882782499154460684) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 7231790286609372577804) (lf 16980484325) (lf 16980484325)) (node (lf 3227987) (lf 1062957271447273520) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1677860873) (lf 117658683621400) (lf 9002983993249698086980) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 927833890268758056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269451923604) (lf 105015977410608) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980598971) (lf 882786895388868628) (lf 16980598971) (lf 16980598971))) (node (node (lf 3288473609) (lf 105564055994432) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 1135002771931463726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2072797) (lf 1004423677276291154) (lf 2072797) (lf 2072797)) (node (lf 8658034785) (lf 8707628904894762926116) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 864770301345923088) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 9298167939321234718810) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1098953083654111240) (lf 7986798663) (lf 7986798663)) (node (lf 3195187) (lf 8117540261217354580006) (lf 3195187) (lf 3195187))) (node (node (lf 15100813457) (lf 1080969471201902616) (lf 15100813457) (lf 15100813457)) (node (lf 5302214727) (lf 882810540257738772) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 846753699786522636) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342685) (lf 1062970465587003440) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 891820483057057848) (lf 1204359)) (node (lf 1368103) (lf 138546787581976) (lf 1368103) (lf 1368103)) (node (lf 925793) (lf 891802892548751396) (lf 925793) (lf 925793)) (node (lf 16846315731) (lf 7748524300655548481548) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 11274616867) (lf 8117540285406610391122) (lf 13624254603)) (node (lf 35737416572945) (lf 131953610063926) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777753) (lf 107764957872184) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 7231970434992514236436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 756683904919994384) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 7896134307331279798330) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 8117197971152999383048) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 1062939679261130788) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 1134986279257047056) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 882810539452432392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 9002857859474782650376) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 8707836073776157229098) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 972892974139195448) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 837755300651417628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16309182611) (lf 105014500982822) (lf 16309182611) (lf 16309182611)) (node (lf 2007269) (lf 6936714443421567451156) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720901) (lf 14631329882) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308920467) (lf 119860592590926) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 891820484734795844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 7748524305053594992660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312389) (lf 92368640737296) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 1080969471739166784) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 738665108900970504) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 9002902910864219226148) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 12214255640) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1098953083654496264) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 8707836055084459556872) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 129749620293680) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9002983988851651575868) (lf 9597689991)) (node (lf 11342766217) (lf 123156577386536) (lf 11342766217) (lf 11342766217)) (node (lf 14832836757) (lf 860290894329774122) (lf 14832836757) (lf 14832836757)) (node (lf 113643749955258445950812216) (lf 8707610881700160389140) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 927848737836482614) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513444) (lf 138553498501216) (lf 134153036513444) (lf 134153036513444)) (node (lf 15101305051) (lf 945864779774967878) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 9002983966861419020308) (lf 2056383) (lf 2056383))) (node (node (lf 48932092846101) (lf 138548129792016) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 9298239990318203011150) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 765686707202113544) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1098969576328527910) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 864791188308672536) (lf 4362346525) (lf 4362346525)) (node (lf 15906463885) (lf 1004423672578670604) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 7969660049559096819724) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 990900775847247920) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454791) (lf 131954482479128) (lf 9002920943954426413126) (lf 92918464454791)) (node (lf 61026184060967) (lf 8855446054063609479208) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254355) (lf 108864469516336) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846250171) (lf 972858889278455828) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 1008919579315667022) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 9297996782744185028662) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 990910671452045375) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 891802890870849572) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 1135039055815180400) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 846751500763332616) (lf 1892551) (lf 1892551)) (node (lf 3326259) (lf 93462246850602) (lf 3326259) (lf 3326259))) (node (node (lf 319523) (lf 981897974504865816) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 945837291984273428) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 990868890009862156) (lf 16175194349) (lf 16175194349)) (node (lf 3440993) (lf 1098976173398360114) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 9002902918560800620594) (lf 286725)) (node (lf 1400995) (lf 981902372551442456) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 1098959680724262932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 882782497342423052) (lf 7852679251) (lf 7852679251))) (node (node (lf 92368171745412) (lf 13087506460) (lf 8117540278809540624454) (lf 92368171745412)) (node (lf 855780147877691534) (lf 113261375242286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 122610311200816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084829) (lf 8117369114535909539860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1204243) (lf 1135024766928781398) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 864791192066850870) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 1098999263142862940) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 1098968476816900132) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129505521677) (lf 8265105194513416765456) (lf 51129505521677) (lf 51129505521677)) (node (lf 1876165) (lf 666607518017028104) (lf 1876165) (lf 1876165)) (node (lf 15503777959) (lf 972852292208754696) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 882798990016839722) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 1098986069003108408) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 972882533879054372) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 7969939272735994298380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 12214255651) (lf 9003002018643323879512) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 123157785346106) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401625) (lf 122610042732600) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180221) (lf 8117414150532183326740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7748434236364146507923) (lf 1080943082922508304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 8043708263219759530048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 666607514862911496) (lf 827459) (lf 827459)) (node (lf 3326221) (lf 7453367401470543560740) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 981870486713761816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294601) (lf 945860934235734024) (lf 4765294601) (lf 4765294601)) (node (lf 16040960235) (lf 9002893888271801679880) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 972875381952888880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 1062968266563715128) (lf 10000375941)) (node (lf 22542605918217) (lf 8043744272225569259548) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564352197) (lf 909832139229970470) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 7969732111551181389844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 12685041829) (lf 119861129461846) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029609626) (lf 972885277557686335) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 7748542319452104507412) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 9297915697060171284496) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472861) (lf 8855401038958056620110) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 7453223270889304653832) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 8707836070477622345764) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 14630469656) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 860278797688422412) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 6051198665889813790732) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178833) (lf 990895278289027120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 1597464) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 7084369471799921393704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832672917) (lf 990896932791222314) (lf 14832672917) (lf 14832672917)) (node (lf 8389615731) (lf 7453250299084138692628) (lf 8389615731) (lf 8389615731))) (node (node (lf 1187857) (lf 1135014320695902262) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 8855256906177794457646) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 1062958370959122502) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 747687701855387684) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 819734305072136208) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728417) (lf 9298140915524447191126) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443613413) (lf 882780298319101960) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 909818389160460326) (lf 3244331) (lf 3244331))) (node (node (lf 4362346513) (lf 100063611633688) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682628) (lf 738671709124853780) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 738667308461096972) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 1098989367538040880) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 882808885621522488) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 119854821228568) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 860285396368900132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 972854491232010252) (lf 7718199347) (lf 7718199347))) (node (node (lf 1006739467) (lf 927848736091652124) (lf 9003002008747719229510) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 131953073193006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 105015306289202) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 891794094777892884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 1135026965952036954) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 927841586850152502) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 5460866824533992112136) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 846766893926121508) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 981863891657768976) (lf 51131384569869) (lf 51131384569869)) (node (lf 6912925767) (lf 1004393985495842824) (lf 6912925767) (lf 6912925767)) (node (lf 131956832239784) (lf 7231970428395444469768) (lf 131956832239784) (lf 131956832239784)) (node (lf 3506491) (lf 7748515309948968140842) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 990900775847247928) (lf 2483101701)) (node (lf 100616656707719) (lf 119857237147676) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512453668770955282) (lf 1062954526426628132) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407238955417700) (lf 9002983962463372509196) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1206973497100812292) (lf 12483584058) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11289920813158002606098) (lf 113262583201856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769369) (lf 882810542942093372) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224653501) (lf 7453367392674450538516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243008891927830546) (lf 6862891436130552741904) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1548349) (lf 9298086860234290741312) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 7748299118475156291592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 11274616856) (lf 778273) (lf 778273)) (node (lf 729157) (lf 1004421473286946824) (lf 729157) (lf 729157)) (node (lf 16040943819) (lf 7748542312855034740744) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 103358120001584) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 878287698908119056) (lf 1099008059235991608) (lf 13221666949)) (node (lf 31339370061861) (lf 1134992876326813724) (lf 31339370061861) (lf 31339370061861)) (node (lf 16443482323) (lf 990896932522786854) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 747678905225494548) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 16912769148) (lf 5301723143) (lf 5301723143)) (node (lf 16443138213) (lf 138552827412566) (lf 16443138213) (lf 16443138213)) (node (lf 53332555816989) (lf 990899676537126980) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 9002920916466635718676) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 8855419053356566134862) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 765703199876530214) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 16912449560) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 105012756152332) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 6567707499954620760076) (lf 16980484331) (lf 16980484331)) (node (lf 3293521) (lf 945863679390810160) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432024) (lf 9002956971651933814852) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 864783495485456424) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 990910679371776148) (lf 105015306240048) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140957193) (lf 1008913531397734458) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 963865985822670894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 1004423676739420234) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 765702100364902436) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 8043645186436697161744) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922720) (lf 1135024762164019286) (lf 140750441922720) (lf 140750441922720)) (node (lf 15369543845) (lf 972852292208689160) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 9002902911963730853926) (lf 3244337) (lf 3244337))) (node (node (lf 12953329821) (lf 963875879145439256) (lf 12953329821) (lf 12953329821)) (node (lf 1062970471896088716) (lf 105013293023252) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 8707601870102859120652) (lf 16040911055) (lf 16040911055)) (node (lf 3244381) (lf 990910671452045360) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 990895278289027128) (lf 1335429)) (node (lf 11342749829) (lf 1135030259721961496) (lf 11342749829) (lf 11342749829)) (node (lf 7584096335) (lf 882795693293994020) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 7748479264659274694668) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 1080971123422527516) (lf 8707836091368343273546) (lf 9597722763)) (node (lf 35737416622097) (lf 105565330604086) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061571222) (lf 1098983324385181746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 990873288056438804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 1135039060579942512) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 1080963974181027894) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942040) (lf 6936606350433440595976) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 945846087204667428) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 9298167898639304491024) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 74771019005960) (lf 118211393151111) (lf 118211393151111)) (node (lf 16107995304) (lf 7969840191345168711688) (lf 16107995304) (lf 16107995304)) (node (lf 3408193) (lf 8707755008982864412714) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 990902974870536248) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 138548935098396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430134419) (lf 860280998456541222) (lf 14430134419) (lf 14430134419)) (node (lf 2007283) (lf 738671705970737172) (lf 2007283) (lf 2007283))) (node (node (lf 86321394720907) (lf 13825761358) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308953267) (lf 131954281152576) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1098983325056270396) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 8707745989688981749780) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312403) (lf 8855139796094808195088) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 8265123235300205346880) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 9002677715489687502856) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 7969885242734605287460) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 1008898681950502936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477229060987322376) (lf 1062954524547579912) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15772246187) (lf 8707809033486695284744) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 115454224302128) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 8117477222917199183932) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 105564391079976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16443400341) (lf 105014769352746) (lf 16443400341) (lf 16443400341)) (node (lf 66528305946681) (lf 7748380189865518874644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745239183) (lf 1008913530592428078) (lf 11745239183) (lf 11745239183)) (node (lf 16443220117) (lf 138553095848026) (lf 16443220117) (lf 16443220117)) (node (lf 1567305453124927516) (lf 1062972120760156228) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105535) (lf 9002956945263654748180) (lf 2105535) (lf 2105535))) (node (node (lf 18143619751945) (lf 123154966773776) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 1008919574282502222) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 7969741112153366380552) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 972868784883105830) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1008901980485435416) (lf 1318945) (lf 1318945)) (node (lf 13624713357) (lf 1004410478438940684) (lf 13624713357) (lf 13624713357)) (node (lf 1135039063399416036) (lf 7305577262904345001996) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277139) (lf 1098986069003108400) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2751602697) (lf 117660831105048) (lf 9003074065242245660740) (lf 2751602697)) (node (lf 1433647) (lf 9298086847040151207976) (lf 1433647) (lf 1433647)) (node (lf 1098999269854576788) (lf 107764957872176) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16846315739) (lf 891794094777827348) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724190736521) (lf 107215269593152) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 1062964968028889170) (lf 1810589) (lf 1810589)) (node (lf 8658034753) (lf 801730896981262372) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 9298023783451228373008) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 9298239996915272777818) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 801715504221143048) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 8707836071577133973542) (lf 3227955) (lf 3227955))) (node (node (lf 15101075617) (lf 105561169854488) (lf 15101075617) (lf 15101075617)) (node (lf 7449731147) (lf 882786897200971796) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 891789696731316236) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 1098999263142838320) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 945863679390810168) (lf 1335431)) (node (lf 30239724216359) (lf 92369446043676) (lf 30239724216359) (lf 30239724216359)) (node (lf 794641) (lf 909832139095752740) (lf 794641) (lf 794641)) (node (lf 16846315699) (lf 7969885229540465754124) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 11275624488) (lf 8707836095766389784658) (lf 11476787339)) (node (lf 62126769446953) (lf 12214796342) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 107758515421240) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792886373586534460) (lf 7305757411287486660628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161207443) (lf 9663873040) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 8855419042361449857082) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564909216) (lf 8707493781512778776584) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195149) (lf 1098968476816965668) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 10469212184) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 882780300131205128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 7305793433487435923464) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 9002983978956046925866) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 990907372917112888) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 860290894061338662) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543))) (node (node (lf 9731940485) (lf 15033720928) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 123159127523406) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 1004411581708681284) (lf 120410684874907) (lf 120410684874907)) (node (lf 9335178535360133824700) (lf 7969885233938512265236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286293) (lf 7084306408210998558736) (lf 1286293) (lf 1286293)) (node (lf 16980091067) (lf 9298239982621621616704) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 738665109437841416) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 7969903257133114802212) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 12482723864) (lf 1564833) (lf 1564833)) (node (lf 12175256455500754599946) (lf 860268902083624972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 9002983960264349253640) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 134148203675696) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 1080971122617221136) (lf 9003074060844199149628) (lf 10134560903)) (node (lf 11342749833) (lf 131952670539816) (lf 11342749833) (lf 11342749833)) (node (lf 16443449541) (lf 882810541734133802) (lf 16443449541) (lf 16443449541)) (node (lf 13872496543863466033208) (lf 9002758786880050085908) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 134153036513428) (lf 16107110512) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101305051) (lf 972886383981690950) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 8707854076080038838292) (lf 2023663) (lf 2023663))) (node (node (lf 48932092846089) (lf 6715398548333900709904) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222010417) (lf 1135020364117508174) (lf 35738222010417) (lf 35738222010417)) (node (lf 1941733) (lf 8707628889501600137224) (lf 1941733) (lf 1941733)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))) (node (node (lf 6509830173) (lf 927841584031383576) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 1062954524816015372) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 8117234002149041668108) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 1062958370958917680) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92918464454789) (lf 10939727896) (lf 7969939304621831503942) (lf 92918464454789)) (node (lf 61026049810447) (lf 1008898683561574440) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587159) (lf 111063492804656) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 990873288056373268) (lf 16846119099) (lf 16846119099))) (node (node (lf 79724123619464) (lf 1135020368882270286) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772715033) (lf 7600923349557583544374) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 1062968266563772504) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 945846087204601892) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 8855364976076177129488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 107764958093380) (lf 1663171) (lf 1663171)) (node (lf 1892519) (lf 882780298319167496) (lf 1892519) (lf 1892519)) (node (lf 3359031) (lf 882798990016774186) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 1008919572671741976) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 972858889748545556) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952557) (lf 1062926485121531916) (lf 17248952557) (lf 17248952557)) (node (lf 3490145) (lf 9002857882564526833714) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p31562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e1029186a317081c8c5518586ae4612895c6fd225545ae2d1916aa35307cc8ad51458c42451287bc37321ed43ee2ab90faa25f142489750d786b6435a144c35b05110a3e1ad828e881f1434207426d840e09b2138c20704e109be103826e8983142426043d186fe0f42204c50d0811101e2868406881b143420642f186b20bc217ac35905e90bde1ac82f6865b0d5c196432786ae0c9a192c357064908f6102823c847f081411f4273840e09ca221c38108850e7e1be839e8937142c24d44998a16126224bc50b092d0bbe1ac82ee85e70d6417942c584120b1213ac20704e90e761be839c87330df41cc439b86fa0e6a249c50b09251256285849486d70d541b5436986aa0da228dc5070a3542de2f390b68993142426444c58a121312261c5090985131e28484c68a33141c28c45178a0e145a28ec5070a390e861be83a0a2f715ac89f4a6f840e45ea2a6c54d14dd0d1e0f78346a1df142c877510586b244128d3c2af229e04ca39bc06504750a2e4178736846f08dc11e858305151f8e40087e28f0320bc3c051a58f5620928d1c73110490e8603685870741468610486750cde0b128cfc0df01b6009a8cec4ff0dfa144a8cdce7f1f8e06246fe519986b6035c86b5197840615fc8a18011047946560ee83312327059c0c951918abe164a8c6c1eb2319299e2bf859293bb17942f1854e93671ff4416c82f105926c64ee8a6713660bf44d84a6786120c0c53349dd86160c0418389dca31f15fc2c751658ade45924f3c6d10db21ada4dcc9e713712c1e5838a34a31b13fc37e8513225a0d8a8c5c37f0b6e153a583cab906622aaa537c53f004208f2194c357065129a602180610101279e4f3830505f629a24f3ca6f05fe2c1a4dcc9e713720be44fb5189858a009c13481790655461e030823c855f08041574aeb85362baa8c2c67506511c6e3fb871aa3070104043518185ea053c043517f86fa15f41ce4239840a15fc11c432b86ae0caa8bec3570cea0caa8bdc5b7014e09ca146c35b051945e61aa81ef06d145de14491758be217b42a7436f8e120dba8b9c98f127213444ce5171a2e2358c0778df2a2e303cc07a8d14a2df39c46b1815b1f7145b601b8384a2d707fc04a8266870b15541c247638aaa167c1b981ff012200dc133876307091eae3fb87aaa2d3043c01c90f122cf439c09847318fee1cc2399c7930e654596028821aa2c714ec29e8680a2c314cc29a8680a173161c85c515f8e1214728aec70903ee0db28adc0d702010d1e1a391598e060db28abc6f106c145560f9836ca2a7024488d50c78aa6431a8a8c609021a04c4157914f820a1ca28a6c1f52269147e384851ea297057c0ad8e8c8ee702541324105906a1dca07fc105037a03fa28fc50703ee147a8a4c0d901f9451e8a3855b0aae41da8a3cf2f0aa63cc28a2c12508850ba61a882e8a287159410d512b869a44aa160c027217a0b0417951418aca44fe024821aa27b142c0a6802702da07523b4c83f0ed144ee3fd873d90761cf289cc4af21a919c6338866f0a9d44de0f9913581ae040a10dc203043508ee102823aa173081485c513386aa0dba898c1690979102e28680e3081544be33b8439098944b63ce87ff90021ffa895c1eb06c944a60238115004d449e1ab867d0bc61ba20d6c1f706dd06ae0d581b90359445e29791170b8d440e3a58719906e1c6238ac5e90c0108562a885650ac63c6481081fb007a08543a887150f56158c81083730aca3c6401e9102842707ec3a48212a24b1bfc35b51238b8a4486409874ca23f1f7441f8734a23b1a3c2e3511b805603bc05751198a5e445e408883510094456347862e841f07ec10750fb83f643ea889c59d0b8544460c08132a21f0dcc1c2510d8b3e170a885c0c5032e066c0ea51098f4e204e4148812833b067407c80c4a1ff1a443174763a1fe1d8a883c68f20891c4638888230c5d4416328815305e5440e2a88384a20307ec10a50ff906a1e8a87ecd8701da3ee287dc035042943e600d8013010543de2ac803b070943d62ff85fd0dd143ce0878132a1e3156c10a50ef8ca2054c24b50ed83be06dc2898741107e1fe2875c3790c0e043c21750e98266439e3a7872f90361cba3dbc7b7106a1c72872c18b0169438e0a3864121c3058c86fc66121bb1ce44008830a1b7179c30050d9837a06ec14686df05e9435e2f4828ca1ab0d440a2864305d61984869c77f107e20aa868c6730989022e04d80c48113022c00880888b93141c28f45c58b92148c2e250cf8b3a171a866ce8b05aa3a6a08bc2d5058e3a2208ac117022a0752205c5f308151b061ad828a8d7f1afc36786c0a197143420547af906a1eda387c70f0f5d432641a8762800f001c001859f04c9431e34885c68faf1c443eb47798e221de2862c7bb10521f523abc757106e1dd2861c5c721831edc41a8810a17f20dc3ab428786b60a1a3dfc7150f7d1dde3ab88370ec91d5641a87548ecf1ddc4148766829b05340a88026a17b053c0a5802686db0d541b650bb8abe180285cc06d047942de28483c508150d8e1a68362a16b01f403f8026a16706ec0e181a8a1631b54369837d06fe103a108c1fb042142be36b86cf02e20ca2688c06500d207524b0c29905462582687cd111a1e00ac0178dc69a1f344469180351a1d3446016803300723442856c1eb06c1) (ReplayFast.packedGroup 6 0x2b5c2678a36a52b13342698a2ea52729bc10384c9014605dc1398545004d2dbe255849f16ca13345b7529182a6126a947c4cd13594a360f281628247190432e411f8246047c0ea528b808a021a944c43309254a1e009801b010d4a160f992838e0e44ca8acc34522b14a068c39136a4ff1c1c38a527d8d821b4c899527b9ae60e9c7ef5279868a0daa93bc171067a068a5adc171065526064c0841508422d6a4c0c9990826260293ac70721b549ce0b983cb098d484e03a9212a43f09c42f5921ea4e3104c5ab526f818203fa936c41116b549ae2f980e3081949260a49248a4d31e2c3cb5267813649962d68270a4230d0490852638cda48f64ca841516ad19b620f84111301165e0b3866d099e0c5491e81948b2b16542988596a4c3037c119828ca4bf00fc062525d8866125a92dc057044d49362f9924ca4b301d40b152578082020a92ac14b05dd04e60b681390349494e0a98498a2d30a84530483d8a2645a434d47858f0a20f2928d19f0519493e1c0837f09854936071828ca49705c40d352498c8e0ba2923c40b14de46aa1e6c3cd02f6131a922c3c50d9e1b4c921c4c724830714865523fa2661b443699230a47b1cfc3c7523b8e1213a428e5239808e022a91bc047018948d61a787890e260c4c0a182ab05e548ce0e284c6a45f08a414482870dbe48ba918c229051a48be0e582f4a45b161c036839ea357038c8d5522b815e1c9c3d6522987b21802913c1f123d548960609148a40b0d5c9025223a2d2144a910c1c50205487e2db90caa43b16141cf521b8fc21ff290cc7e90ff50d8e1b181950e7e1e72279c70109e5485e3839154817b02f489e51ed82ce47b290ac16d02de009a8f6c33523d9484e0a28162a2b307cc8ac521182e245f2907c6d10db21af2906c5c724171c9c40c52098e0219d435e52078c921ba2902c6790652186e30d86e8a40707bc383836ca4031b4c14651ff806e02ca8fec063010547ee33e832a89c319cc27086bca3f31c348fbc749220147d619b86f106c547ce19a85dea3e31b6c19551ef82ce47b63358314a3d71c1428e51e98b5a09ba8f3c70522a147961b1869d23c7208c3cb51bb8dfe46ea85bd0b7078a038406e84c30876009a8f0c70109de46c28efc287051a17b413951af86c246bc0b150d9a17a0bd2322c67f0991177e3358167069e134c37781df09fe1fe43fd87890e7a208c18a83130326065434e869b21b202442cf8609021a170c40890c9020a201413282af0c8a177c40451db8cf2476a8eec0d50205476e0ba82c3065947661e883eaa3af07d48eac0d9020505ae0b5866d0629474e2bf823a89e707c4279851ca3a313bc28e515183e245428e7c57d080d03f60e280fc897b05a42688669097947362ab90fb2242171a8e5c0c103da47028e4c3c50815471e0608100a38b05f433f84c6a3870c5413186c0a383036408051bf81ae1b0231cc5d50c721ada8ded13b032946ee2e990daa37305a40ca51b781ae46b28dac0d9216d46ce2b08592a36307d428e51af8e721e728d6c5e90d8146ae2f986c0a313158c2be8592a3031f5c3d451778cd212ea8b4c8230ff5457e1aa836ea2af03040d2515189e2147289cc1ef22651d1602e805f03a9003e0078744a26306dc406511d8bce103288ac03f018a006c040510b8cd22002878c6ef21db134c28950e58bd20a22871c0ab01fd436634d85530d3943561049188a15b011c88542c186b20b024dcc4ff21d908de102823693630d648c0484986b645da423c20122a1211625490e2908700cc87248418606435241fc553222920ee2a9911c90730c0c89c4837936226e241ac50722bd20be1a69156905307ec8b4438586e60e123b9c5a30ee5207638386009003140489847f7837e43620d6c70503591fae01c90f0833b00fc0ce411785a6045a106c1fb04190d961a6836484cf07fc133426583fe0992175c35105d5089e0fe8226844707f4111422583fa08921e0c37707810a061a982808563080415842ad84020ab23d0c34d21590d861a68360885b0de4216439386ea0e4a214c379085110c61bc843088570de421544bd8a0212f23a1c7a10e851e7e3d0879e8f0b1e843c241b7900206da39fc8010e7d1f0e40087c28f2720043f5473990021ce23b8c7930ee11d4e3c987528e4f1e4c393477d8f261df2007c7f7001d1fce3fb87f28f9f1fdc3e747258fee1c923ecc7f70fb1169640e85a48ebf20743af47e1905e1f823dac82f0f69208e41d88388fd320ec3f4478b90761e2a404c83f10111c4e41f87128fcf20fc3f347dd907e1f723c4c83f0f111dfe41f877e9037206c41147f190361fc23c3c81b0f0d1fbe41487ee8f9720a43e547bb90521eea3b7c8290edd1c8641487208f9320dc3e4476d906e1db2402c83510091c3641a870c8fa720d43e946cd908a1b3241ec8490d99203e42086cc901b211c366480b90861b32404c83d0d99169640785a48a5f20242974807900e14ba402c8050a5d1d1e406852e8e8b202c29741b78e8a06da3a1c747036d1d063a181b68e271d040db400f8e26003a386c70d001d0c4e1a78312862b0d3c18a44bb8a0212ea242c5030909121e28184868803141420043bf86ee0efa1e1c37707850ef61bb83bc885f0de4217451389fe144a8cec1eb2339465e12d9196a1a314248684a6984b229a21b7c1f706dd)) (q (ReplayFast.packedGroup 6 0xbec4a5530186b20d6c4dd92cb85f62a02632c35906b608e412e81d1037e03ec1aa8b8d18ca4bfc1af92cb13814bfe65682d1191d31961ab8c6506be2e645e78c5b01da0c444a64c6586ae0d5455189c10622316c5c8815f18c94bf697e872d193a31dc66c82d119260b5c657835f06ae0d545c68aa30622317a97ec3b10e5a0d641ad823904ba2fa497dc3a317414be608792f786ae0d6497182c50c2e33e297ac3a717114bce086810f181e4b8c61143398d260ce2978c35906b608e412e8b9917d20e9c65052cb86b20d5496592ef86064bae1848a96971b0d5c1ac835b04de2e3413652e994a20a5c52b52e786ae0d6496ec11905894b5e86e8160a587206c31650c3813609d262ac091015d314e2db80a704e930de61b842c989f1d241074c498e6204ca623c5a307813106017802d17c930fe303842c9873141406881b69243248417e8922986f1f643a84c098a3a11642e44be986b20d6c5e3c58700da08fa5c6c53b003608fa396cc5518824b0c6048c39006a2f1c1f18c530aae30dc61f90c318aa31049618c09187200d45e383e318a630dc5c683d7188e000c627872d17d20f0c25c8455189130e662a8c4125ae314c1f183d5178e311c04992dd0ea21c9405780f318714b7696e8c38a5af315462092c318124b5c5e383d7188e30fc972c557220244848674c3f971a313c3968be90d1e30fa96bcc37258630242ab8b8d189e1cb45f490fb0e9a204c2e3883b187f1a5461f4c55a5863024625c03d0aba443c3d68753220130fe61f82d718a92e369618c09171a31041ef83d307c2314c6238bc70aae30dc01a90fb012631163a487510e9a1ebc3928813078202bc20d85c2971b1cb45f486e703a206fc1d183b1188a2e342be804100c60e7404190cb07b6040261ec063073d30ee04a85a307851cb6972872d189e4ba43a7881b2586302401c87510e6204c49738c3b1896315261dd2d7187618b41848c3c98974b0c604803925ca1cb462792e90ea21cc409892eb1896057461e52eb8e5a116c62752e7a586302439692e7189d4ba69618c0900724b9c88041a183420d2a396d2c3181207ec3968c550fd61cb462a8c3b258630242ad92e500721d443a7873110364baa396d2c3181200e43968c410aba4ba43a89100a5d34b0c604855d00722dbe3d5910e8e5b132c0e686dd06ae071c37183550c76117c2298c4b1892131424b872d03024ba2396d2e52586302401c81330e5a1cbc3f7874f25de311c25c8b6f09ad4bbe9618c0907ae0f545e390fb18a54bae099862f0d064baa976c7830e720582315c74f103618aa4e9c35906b60d54572830313a54bae0c0835706aa4ba60c6834b187d4b9e2ae8c410aae0f7c62952df866a2a8a61dc60925be30ea972c10f021a312461d92e386ae0d64970c1250c420b1296fc35706b2180c30382c5024a312295fcb09060627e261bc59f257e30da2e0c8130b814b769618c09041a093c61e52d9841a1c8405752cd967a0c0c58252c386ae0d54966804925a230dc8a1825f25864b645f482cd05a630ec61f831115454b0e96680492286097c5c68c39187a0d7c61f82c705a60b5461d8be918aa00b496152db86aa270296ccc3d06aa2e340ac89c0a5a30d5c1ad92bca59b4b3496b8bc705a62fa401982d518aa0b1c61d8c3d25874b4496152d7987a4b561ac835525a72ae454b830313814b4616a8c5505a62fa461e81d1037e1564620916504be040c5c68c3901ea4b3e0ac891ea59b2f1c61f8c3d037e071c1aa92cd17d2068c0c48a2906be30e2966c04d178e30f40e881bf06aa450c12f8c39171a03ec1af80ed129d4b2e1ac835525932ae417d8a9ea58f0d5c1ad91e8a58b0c4455652c38c1204348d182af0ef60414398881f02620c2431651a385fa0bec09891a30c594b0604880b2a57f0d5c1ad85990b3a09d40538c468e431c843a652bd813609b2873c0390262439c10852bb89124ae62be839ea56f183c089842ca56b440431692b390361d3a958c6090c591536254854ca55f0d3c3358808a55b1dfc3ca52ab840e0814144461b8c3e186a954c66b0d394a9e01c820ca54b1c148d852a38da21262950c1f50e0a172294cc70d25271ca40985281818207b40d45103a206084293ec17d0cfe131241ec6ef107949b606980d5004d474638091d0a4c3059c3358312a3df07dc41a51a98c8e05241755137866a2aa21b7c1f301ae0dbc93e512989a606522a6c1470c8212121b7c1f301ae46a404d854d050a081c1b7926122660da4368833b04e6151405f8ad5a17a009c15a82f28a9b0a34369836d0676477a1b7c36f2352026c10380d703e62b541b686cf0da60a342a69137007e01848c380270a7609cc0ba82b906512c7e224849a95ab0dbc8d4809b01ae0cec8ef82730a764a021b7c36f226d165e04d820722510dbe8d4809b03e60da419d82730a8a035c89986d3051a08ac10e8343065e1c1c36a86cf0dd60d541b7923f04c6081c0559159007e42d408f92930b2e4a6456d45978b2e12ac58f8aab883a28ca2cbcaab146a165c56a4b77883a49b258fc1df237a2ddc26985130ff21e248f7841d163d2dde20e8b76a37b077c0b484cf237a144a2cbc1df0b2d4a6694d9298a53f2a7494ec303028a190c175529b95b612c44e452999392210454d5297895a12ac4d54ad7831a063c6ee4a37a52a) (ReplayFast.packedGroup 6 0x88c293c52b055d0c4e094835706aa0b6c170863b0695068630289d11786068461982cb1822304c9688c0b0e7630320d0c60513a22f0c0d092d11815068630289d1182a149c5e181a125ce2f9401d835706b20b1408392e31846181c5e7862d13a643dc61787ad19f21ccc099813103b20c4c60841a1a5c6308c30385431776302c0d08c2f1042274e1f283dd1856307c04a85a3097210bc86283c29043150c5dd8c0b25c6308c303800525e62f941648c111826443c3d4881b0c5a274c60641a18a862eec605859f25c6308c30381a117ca0b2460986910c5e208440990c683434b8c611860725e22094317868306ae0d54348868f182606846154b91a5e2205c2e349d193a20b3429392e3058e2e445df8c9d17de328c5ec8c9a977f2e4416389d1059e0b3429392e3177e2f4c65792d118ca317a5dfcbc9177e2fcc9688beb0e762fb25e4c6d70b761b7435c8bc917c22f645e84be186aa4b445f08c5d18ae1a441af8aba97c3043c303803b0d7a0d6c1aa8bd918ea09e45ef91a315092f7e1ac835b15012f6667c8bcfa5e220925e4cbd919624b44640873b18c52e4616382cf17c232dc65692d1172231b24e8c2cf0c0a274460d4b918e76322a4e8ccc913a22f7c65582c7196a4b44635873b1911274629389d117222f3a5cdc75504492e461638bd1258e2f2439d8bca93a34b1c971917b059a0b1c4e88beb18c6316c01d810f173604c40ac825f17212e6e39787a921ed274631286bd06ae0d6c1aa89d1193631cc13c8a85150611d41998331152613e451149d1a2f633345f98cb10076181c0878c7517e61af41ac835b04f2097c5cd815925b6468c4e84ccda2f61cec5f68c810076181c087825f17da0d645c9815925b6468c4de4cc999a64b1c62f82c7195e319464e473b8d7a0d6c1aa8c408a4f181435e835b06aa149c2ac8553182a334c16392c718ee32bc64e8c4118bd149e30292e306ae0d6439d85551836185c16282cf05a2041c611852717c9306e35e835b06aa30cc68582c7258e32dc6568c8b188231b2293c03b0aaa149429386bd03fa0d5c1ac8617058a007416582cf18262f0c6178c111756302c66487290fa610b423c83dd183e0254386805b2572306a664c131026605740c68c2708b630aa39dcc15059e3362302c6bd0e7615742ad8cd905960b4464e8caf17ea091401c8605254e1d443988131026605740c68cc908b63332602d2d5180a1af25dbd10f2212170a57bc08304c11cee9628cdf0d7a00f45db4605820e4be2189c62525c60aac1ab835906aa0c0c1848af702ce11d426581950e761e2418992610c0a18ba97ac1d1037e0402962ccdf258a4b52978c7ab21ed4b5601e8b6ea58b1af41218c7299bf337c5e950ff848631da861c05702b201ea66fccdf18ed33e630390fe99bf1af41ac835b06aa4b4462f827919772a145408a9105fa3272632c6bd06b60d5463b8c4184f20d7c5424c05848609146394be985fa0c244e849d38d7a0d7c13c89d297770d5c1ad90c2976f09145b7c21116de1d425d8c27918ed2eae1ab835b0b5a430a5d3c09309720f0a5d2c02305892e861078b9da242170a5cac0f512b12e262fd89588e5b1cb440b4b8580c2495a5c1c71d0f5e0f02396c72518a91af63968be906b20d6c11c825b04ba1af460d83ab17111af635e872d06b20d6c11c824104ba096c5f48ba7174215742ad820d0ea22e0c5fa8b85180a2fba5c1c72d0d7a0d641ad82391742156c5d585570aba149c12d825d174e07ec2bf823f003a01545f487490ea232ec5ca8b9d176e1c341f183d51706024c5d24bab86b20d6c11c825d17622e625d0c3590e5a0d6c11c825b04ba1af45d38241174208425d3c03918822e125d0cba10d7a1cb41ac835b047209743a887310f56337c5c28039174d2e56086810f25ee2e525d3cbbb170a2e648878b9d08be114c5d58ba702ba319266fc3b10e5a1af45d0875117620d641ad823904b631045f48cbb997630163988cdf08be111c6028cf902b23196087813097632fa46508cad25e232741d6845f19492e8635e83590e5a0d6c11c824104b62e8462082110d7a2e843a887ab17621cb45f490f7074e2fe25d8cbb125aa2e825d8c72d0afe1b9c36b856317620f7c300858c976318941ac872d06b608e435e825b17620b84971847097631cb40e68be90dc6111c24d86d7037e147425a4ba18d7a1cb41ac835b0472090412e8b85007208443a487510e9e1f4c39887ab103643dc5ce8ba1088e11645d38bb10c0e043c879862f09a210ba35ec3590e5a0d6c11c825d17d24b1435e92fb17391af635e8c650ab60d64396835b04720904017821118ca00bc96286bd0ab61d443d5910f25ab1cb45f48cbb875632ea962c72d17d2118466f8ba186b21cb41ad823904ba2fa45d083a91755337e1d583b519bd3196396835906b608e412e825b17d2306c5c492f5182a11841d68c268d7b1cb41ac835b0472096c97e86bd08d630ca35ec3590e5a0d6c11c81bf04ba4bf40e88c6507c20f5c1f1810306b20d6c2bf823f0036004411c825d171a03140cf93030dae1b7435e835725aa326c62d92ff195232ac34a92c4a6072e4c6428c7f191231d401793018d2a4b92632d2fd18ca11ac6454c6586b21cb41ad823904ba07440df80fb25fa118463292d5195a0b5c64d52d586b24b549808297123e))) (q (q (ReplayFast.packedGroup 6 0x3129b6c4f50d6d4d569aa829b0532253a9aaca8505462522791c6d31e460dac36d85650bf62adc9b6835f0ac21ae49aa8f1ea6db1b4c1b58ab726da3c3a05ac6430cc102c605a800301614de6031917ea6ef10645605375a6ea253c14f893ca6eb0a841518a569e9705c41944f238db61b4c79185610d720dac2b28f1d06be3d2a9b9c03f0dce1b9417182dd023242d4013805f21593d2e78e8f4d15762ae434982e30cae3d2c22e8f46a6e30c2c4e0536f81ae0a1a791c5651e454db656f936b8612272a9b4c297151d4d9e06b936583da040a9b1c1ed03451e163358784a6c3182408682b0a6bf17cc993535d82660034059535b83da03ea9acc10d25f94d5e14e8ab6a6ab1a445705353803609c29a8c92d129a0cd44ae5137946644dc57049d386f2274a5d0c55717412fbe01a8bee8583152416046298aa618a2861c24d218532de2528cb6980b154c6024c1b8056306a894c1df2251484e0f09212a65315e4994487783be21da9a7c03504214d3601c8210a69700dc88750cf8aaa433a61cc353187118e627a863890731bd441c534184ba4d02991c14f2645498619a9260a4e7139c93951f583ba47d28b6c37322d920d60f988348ee707fc3b941ad86aa06b23f5c1fb0fd51e8637e87a0a66f010c99b511d81b244729a4c1b9038a04029a3c8b7082222fa9a2c0910b3e09928efd1df04d94d0e1e480dd0811494e3289252a6831584533533f8af215ec374533989ca4ce2174c64305d14cf62b28260a677026c04b86c0a67310cc99a533784be450a99ac17309894cce0f88518a6634cc420f841516994cc64c6841112f54cbe0228082a65b1b7c36d862313b94cae1e883e69b5314fc29b858c932719dc4c94b5596aa0ec41d5906296ab36a41d18da2932705cc21f84e7098925fe4bf8993082a10845aa499392fe25f420989928b5f16bc1e853298b4e157c2a7497f883e1074208897ea64f16041ce532580ce0752991c22f05e94c8620a8b28a63f1054585531d81a217842004d1b9a3603bc07a8dfa9a37346c0798d6ea637143406c81d4a633078c0b04877899e144a43ac87510ee153a98bc1dd03ce078c48d52ff89424bfa3f7c7ef0fa94c562f5854ea627137c1e29311a48a14740dc81bd098e1b6c865470983ee1c2428d530f813609ca986c6d30db61ada985c1f5020148960f69224a38705940e291c2a6131b9436a8600a60f077c0c953058196033438e80aea6070bf417d8a14a5ff1bd409152fd8c120aba51cc10f14714bee0cf9238a1d300e48748210a5f31f7441551bd8dea46f2632c4b918ca2e9a959c043010d2e8e9598210971f142c2868ba307422e3a97bc09b04e14bce030928a93a7044c30789d28c531a3c31452f184f22f4a975c6070c594b9e0798c54a5b7044c15852c58b5a09ca948c1eb0dfa0d94896919c989b142c2868c4d0742338a284c50b0a12334a947c0632305479662883a119c9478e2d685d6a34f12e45e151a383ca26ce37a8513136619828c2c6090c5d459e283850b0969453e2ce87d50fae1eec3d483c300060e128a2c59d09720ef287fc50b0a1a33225f9c7110f51120e284850d0903029c2db83d087ff00ec5f990f687fb120c24083ff07fa44c2067c01b0189033606680cf0e191a668f186989a17142c2848ccc99f30bcc17a82b7046308c42a74a11899a273a4d3c9a719f228342698a1099f3133c2688a1697e72fcc3d64a09894a12ac2588a0899bf01840434cd984f20892669c11b088533361c091449993018c1cd469f8dde1a7a65bc6410dee0c241b28cb18f3220b433049e9866e0cd44f44caf8de219a48f24cab8b3a2ede2aa8bb68c1b183433582b099470cfc8c249a7934e4a3c4d440fd837203f2635c05b04493196296842e98c743ec622c0930b3a3112613c1330e5e1c8a611c1fb0ea61faa60fc607107d1f665e1877b8fb21dea60dc0ef0169305604980ae9817024c2ce83c0980b33e40c488250e6243ca5d8cbb104212fd63ed8bf38e6604c25f7d16721f52f86328929097b31d3c1064bd3844a0a9c3b78758979f46048874bc9848608425d8d0bf0e95292e3a887ab007a1574887452b8962292a111c2230626157460242238626068435e8c9317a62fd49688039021a317c5e4852b1762088a295d0ff0d79088e29587490422149429082af0eae088a295c755020a14aa5e4c1a119261af41738c9c86c707741b14bc38226183c2174bbf987220325ddc00d05612eae3cf883295f7206c40a49d385621df43a349d1866e2ab2189c1a1182a0c4c608482182661cbc3d4910e8c0b167c2e34313981e1af41738bc3062614942aa8559185e30cc5d58c0b0c0a20844e88be508ae308c08989d2947312e421749d1821a00ec098914f055d208635e82e706b20d5497546059756302c1ab83550c0a0c4460986b306960b5c0c08be5021a00ec8d3460586ae0d6457d4313981e0c4c5f286050d7a0b9c4e88c33147220846114a398c121af4173835906aa044c157877b020a1f6440f842f0c5e18b432b8309184e04fc22e8a3909a230aa4e8c6bd05ce115c2318c23184e183c08982af0ef61f64253842c904330cc36b81bf06b211442258c2b0a3a309c32b85111629181635e82e706b226f2189cbc3181e00ec08686bd05ce30341248313030204cc968872918161d5408282790a57) (ReplayFast.packedGroup 6 0x1904243513d8f2a1e82420c4b1108144de9aa895922074da455b4f8da7c64e4c55b8291151d3bb64e089bb0532272a703d10300f52ca62098b2886430c840ea474b88262bfa2fac6430606198220bc539082e4fe43a58f8d139601c4776820b0a6e1b6c36986df270a2adc0f18adf0612381c0fa938701ee17d49c88561065e1ae45708337146602dc9b945f5939612c410a80710bea08a494f8a9d0f060514a0645f581ee01fc03e85390a6e14cc29886e70dca1b7c89b85f49c0f272c56f83090962085403f807d00e2039c12085390a6e154437386db0da61b7c56c84b508222b0406c8639070e2b8412e9391066e312c51993e11c0e07b489e5137847e44dc85a90bd05e604840ea513781b244da566c4a715995046209841d157d4f36321814521c144de04c809d26364e3c2044f8d8ac61b4c9fc9385082e090477685511f1a44dc2fd92d520494ec634a8691209944de14c8413226e0c2454885f3158544de9d885f313853e369fc84170e961b4c9c2913703ea097429993cd0bf6104c9c38f6b155e17cc54292f704f23e329e6c6d30a724fe49c28ab9082e1d2c4e081f500fe01f407382411dda14dc29985510a621b7c1818a97041e0bd43a68ad50396054c3b7839f054a09dc2fa93cd270d44de89b8299273b107454685f32713104c55f5137883a2ad23a5d41127f2039c20b82411dda082c2a886d3270a098455b856315be44dc13b8229054e2a743b682fd0e960844017803d1afd44dea0893f9082e3bb41058261043a158429985310bea2b7c9c48ad90da64e1455b81eb01b21bdc29c85370db61b7c91280ff020602e405f81bb13960c2441c939d153a200c99182f30f3e18e40138361057e44daa0bc4330969505655a941385322a32a08d3f92712104c20e8abf0be603645468103053207cc55a477788f212d23b9c27918d61ddc3b94bb1976231aaa07c16321ba19729fdc0910a5209929fcd3f927ee25642f98a8f052e4fec55b540d8e72058aa05c0f31a3d50260a982f4a80f16745d053f9a7ee4fe44ac5401883a255a9fbd3f7280121063798840a80b00f41084b9b97361d22a01c01d010550069aa85f327dd4ffe55782a312a14ff69fb895927f7457c20f8ad8a7f3105456053f7a2be10742108956a7eb457c4bf45c18b821d32003c59f0b86204440c90c90ea6001c1084c6b8aee31aa9f9c56105c54fc60dd85c8a7df10842098950a7db12c442053eb952e0a8c4a553e983ba4f9e19b882ea7cb4f7456c47978fd21e5a9f1d39314bd313e3aa8c4e98ab00d49eb8c54a7c300d405893d78e42084220dc6d32709105e3698417270a106a20bc41b27b64f5c20b8ad9156e0a4454793df8be64f762088ac0882f0a7c55a829f272617cc20b8aaea7af106c52f86d3270a4f5c9edc6d327b313a48d853d7a72617cc52c841714b9202e334880a8837106c52885f326ae2564560915f08322b6220dc41b14a217cc9ab82a112a2457c20b8956a7ab06c40c9441b94a217cc20d8a5ea6eb1e04174441b927a106c52c4a5194a2297c4ac8293151d4d5e9ba8a5f26ae25629e9c39d01be0a1a9afd3c100da4d7a5b5c4a316d54e1e299853122b64e1a9e8c4b5088a126a9e7c17521694f3604e8408a7970c5c17053c98dee46ba9e3c069047934e612a82491a714e1e9c38100a35f078c8d753c584f238d20ccc09903314f0e02f849aa27b02dc89e53c180da08ea59ccb2b08222ce29dfcd4b04963baa86fc64321be484a9cdc0db27354ab637b81e325594ef60f193b799620d829c7c06b091a0e7a8dec4af23793c8e36d86d3271d3bb679185651dda4eda9ddc33b068a2aa457084d30bbe144a9dbc6d3277616549db8071065e1b7c56f825d13964e4637b81e3061212c41b0879905164e429dbc6d30ac62b7c9db936b27772adc8af938515b24ee620f8958a76f34fc1d88f10a76b03cc6f653b3895e2b629d4c643028a44c2067c011019d4e769c4810315b207b425785131466132c269939ca74f273456d84a3159906660cc80c494a3294414a82a1129108963bb822494a324f414d8a50a74307e40ea537f89660e62776c5651e4614cc36986df27420cec8af9133270a06ec9d385632752097417a85fb1dd93bd614d89ba9ddb3c74776897f0be609bc9bf8ef504f226ea9bfd37f04de0c0c77a827915014ea62fd93a8a74f02242fd93a6a75b24f403c891ea74f3c746a7825514ba108c49e53a18aca16549d093a7276217ec2b18f2f0be60e8c9bc8f3aa74f15942ca93a1274e4eb49d8c9c1053226ea9d6c26104524eb44e653a9a75e3cba9d0d3a70bf6158c2988f2f275e09741d18f3b27421b7c031839f091a45fc17a85f325de4ea455c53af8762353a956d29d255a0d829d6c9c127570bf44de53a985322a4252dca5b14b14e9e2fd8f1ca71307d42998531229a4e229d2c02d1a854e8e0fa85c8a7430ebc7a3431d863a09ca52dc38d14b54e7e03c8a56a73b4c345704a5386060c2c529539b81360a1a9ccc4b312a54e5e1c68486a72b2704151891ea2d345a44ad5393a7260a6414f8a50a727295c14a8a84a723058c0a1814505ea2a7294fc21d04524a7a9c7c4ef0d6d4e365298a61060626ba9c5c1cb01f54e26081938781b217d2896d19d225a1e829c2c1f322654e0e55c93818546256a9bfc95b26fb0a6c548537b8046)) (q (ReplayFast.packedGroup 6 0x190c4ee814905560aec1748785144d0526442888713ba18dc2ec9469265a28b421c8149101628ba463c4af0dea079451488ab09a6514245dd4370bbe106c46394850bce50f436f94650db6505409f81ed095e1bd40f284ff082e1764551946307020df44588be1066622ec3d08641255e1e52a31c1ed02712a8e37a84ff0bb222cc45a944f1546277428982b70ff251a4a31548583da23144648138a89b233c4688138918f12bca1b85df083602d420b86df27f2178c2f2944d288e233c46888c728aa06ec0e5814b0206040405c90b4a89b179c257841729064f8ca265483895e1bd40f286db0dbe22cc45a8a2913ba134c15b86370a2651a431187fd1562109c3f0854ca7f34fe455b513da55e44f2a3bc171067a51daa40d3e31449518ea318ab08c6718cc91ac6db0da648d29bad3750e8151fe0e58102a8f7134ca2654518ffa144aa1bc6d3270a177a09cc0c109ee03fc080934902720694020926ca777072c08052358ba64db2463c8cf11a2153a2efc41b016a177ca1788c712b2179ca2548c7816a177ca17841b2206179c20c9436916f514455c48ab8f0222cc45a8a9713ba051409182e928de2ac2453ca29052e288a2efc41b0bbe2b7c4ad8adb0bce106456145df883602d420b86d30bb21b7c2ef8ad912ae2a3445f88c11392179c0f0835313ba2afc282913306d606ec0f78a3128f60d145538add02ce1bb43359455153605143218bbe8bbf106c2ef89cb123e179c20c89c28bbf1b4c1b5832f226607bc0eb86f509fe106c05a84170dbe12bc2ef8959129224b42f3835328f60d144a8894d12ba03440b3866b09a6144c4dc87f9028a48d44a545df895e1b4c1b5913303de06ec0eb86f50836105c46385e70bbe0c0c45384191531229e37a84af118e17942f385e30dbe0bcc15b8419116d177e20d86f50da60dac89981d703de12bc46385e70bbe106451545df88361bd4369836b2266075c0f784af118e179c2ef834508322b122efc41b0dea1b4c1b5913303ae07bc25788c7065e06ec05a841709a6144c3fe87f905161e249dd947b0bbe051407a928c8bbf22ac54a88a70bbd4eee36f946505e60aac930833b11620adc4ee48c7865e230c46393bb146551f621a8496a8f71b4c19d947728f306e41b654778bc61b6c194832b04120aec138802513b951d62e986b6a8c719049574a87950e2aba5adc6db067a2d6ca3181a2a8e70e745f0547188720f14260546d8b4e175a543c299150d50560b8833d05660ca29fbc4f70355106e9fb86d327b202d420d841d28295196102820905e1518e2d892f6a8c31b6c36993ff89ea1aea9eac1d90a261ff43fd828b0e7a4f540b053df8af2163220dc41b27ed4dde14c8a22a62b17bc98a40b5816a4ddc2f486d327be4f6456c53df8bd24f7a9bbc5e9016a105c4e585e915be17a49bb8ad912b217cc56088c5119245d49ce93ff1596447e25481e1223d4ffe2f985f10dbe12cca3053778bd217cc9bb53eb85760ca29edca33066e2b829cec30922be2ada242c4f1236102d624293db01694e0e86e9318a427137489740b5a8da4e54a369383096251b49ca946d27061bcc2f993ff082e17c42f69463273a1b7ca3292c927d61b0c0a280b5106220ac39c877f24260ba44a9946f855651a2361c6c3253d51b68af8484824720b40a48625024551ae0388844a8d31b6c36f84350c6e188aa33c38106fa22ec5f088aca8cb08a415b82f0a8c7514c15188b3116a153aa30c43502a3125c24981510739517e1c0837d09254b2697792c8a8bb0f9407f523f84120e04310854e8fef48fc11487f6a8b72194433854ea8b3232c466854e916f22dc45c854ea8af22fc460854ea8ab0adc17953a785fa02d29cec5e9082e17c42c85249807e021a242c2772739052632381490db61b7c3f087810909282650493a68d8719043ee882b0cc1198e0a68498890b121492484270556188a32fc6630d86197aa29c85310a2153a8b4d16915bd51464ad8297152150bea178956a89f132c26984cd14522acc0608173034951362088a2aa89710444a85449813e09c2a23ca9314c60a4455d544595ba50f62088ac4a553051c8d75223a4464aa2a1dd43b096950e6223849aa5d30cdc5184417a8724ba420b943d288713a4952543d882e179c2f4943d28860a4454384111519510e2f38a5994b2104452e544183b22112a1ec4170bce50f455a943f88222abaa1ec41b25d150ee2198be0a5d34ba4a1cc58b082d50de5578297150d50d6558911f80ea447aa19ca93052e2aeaa18c9bb052e2702a17cab5052e2a32a16d2d70cb9509618b826ea5d3105c2f49425053b0a74974894f05222522974c93d053b4ba414e8293150950ae1599104a85307dc8e85425882e17a42f39429285625442089424a857105c2f485e7052610545435425a2be5092a14c93d0bce105452c5427a53e254a901c343240550964ab829315191a7e0ec86ed09a612bc911869ea84720b405a542195b60c0c54d5377a6ee256289dd13b0a25507e16282e0a83b018c204541b92ae0a6c54651c783da471aa0cc4df0a2d50360dc84c4962f0c2417d8b16882f157c20b511f828e4a7c88f8162a7f32b8451993e389a60cdc89644f989f21aea9c9c4e90a2d4e4698583e523614a7e2588147253d4e1e1598ca2a6e70514174536988262aba94fc38d090f) (q (ReplayFast.packedGroup 6 0x2cca911c6fb06c9106e911830908352be60b4816715f12c4e58982fb142521ae18482fd10d54e2e9c58a30a82b12b44e653f986622aa29c5c331154d33e6a328cf8846351940a9940928aa08c2938c4ab25352de67a581e303ba26a25bbc43709691e863cf87a0962b4c0c58a4b2396ee49c45bc4a4f893a4e2a47bc8f7110128f65278333066e28f2527ca4f06622c8a9fbc98b071a260a9e7c92f12ed276637386e50b6209d44ec809f03a94ef65d5865e844f016c11353bb827e06aa9dbc13f27ed43b637684af21d94e9e2818641226125a627483ec925f24bc498833512d12b9627586ba92bf2b944af538b8cc62822497c333066e24ba59ec1e303b224c2573c63705b92b9657282a315cd2c166c683a7204d2b965728b0495e7236c24d4aeb90121a1432c48ad856622b41944967866e259632182fd2275258e01f808292bf258c4af89649243259c49083090606258a4b3c97512520bec4b34ae585362b92573c29715cd257e14c895e933317f459949619332258459e829715e525864b08aea93334e2c4cc539d8822260a990d32112e14e2e4b08974a5b706ec17a52d7856e188a966c4550c4548d630492da9343269417e89a0a447106c17e886ca443391c01a8ddc91ef23dc17d88e4a4270dfc1bd83ea987340845b5c3a320592bb620e841313fd2a262699222945f05e49e749ef83ea47024ecc0a31871275e01e80391d6527561048121216912864ea89d9145e275c2508a0a93b327545448b6b13b127565768a2f13ae12844f7829913a928be25784a9145d2bb654489d909462bb289ec0d9081144ee37b93b6a20703540374f9d84f231aa7c2c9e505fa27d258bcb1725993d8637b93bc9e9707ac0ef81e513492b569918ad49e473ddc13c8f9c99633e6c13c8f74987316c413a4b5b8ac64f7a58cc581073129060dd938a93b3276450c49f7967e290419a8b1893b327dc14c89d893af284c4f9829913ad2cd699182c08cc7517c3314aef837651fa51fc9f303b228fa455c61711552bb65778299166928be5178aec9667157c9ef4af19ec209e47c24aa38db61b7c2a48623087a009a544cb7916760a645784a2f96d20a645994a278132025c0ea4943809603124a0c9430822250246dc067073923262d88270918f028c0ea48c1858e0cb245dc1b9244122be1598ca3115b070c17948aba47e11ca454c4350969229e27184c090e706ec9dd45df8612177a405c5d31e451f0e1c0927d121d1e16269913b22511da62d8826e8e2719040a386b9a5ae19822ecc049011513e636d86d30d720f9435d4485867a0aec7a5441b90e60c0c46d42e98f861e72140c5790b2109ee1bf83e682e3107ca254149840a080c130412384a2355a05ac149016a106c4e585e713861b4c9ec8415123d02d60a480b50da6048c8af93d9116d048e0a4812323ce106c05a86d302e2440c242895882e30d0c8ae41238292106c05a84170dbe05c40918309273a4bbca328a85116a28a42f3835313ba0764557880b28aa1414068814302a61d0455887e1253d048e36993d90e26179c05a84170db61b4c2ec81d904f613ac31d82810d761bdc27c832f0a2e0d8424e84b30f321f843b48123052e509c4a8427b816a105c13d86ed0f0a12c40ec86ed066e0d843cc882d0fc213e405a876902460a5c9d3894a82471e04540814502460ba4a378a888ed313e431b854b0a92105c36f82b7220a51549968143084e46bc2a687688f0b07642f38a85116622d4557894f06a62774068880b0962179c5578505116a22cc4ee878511562a5c0a28740901705940b4921315651e1615b910528691da603a89528e27106c05a86d322064f644ac45df8c8212c40f186f7066e32c441744f98bca178c05a841728a613e414b88a28bb3229c49644f98bca178c05a841728a6277414b88a4879b06ec28e427ba86625720b8d15f0293106c0a489cb1392179c20889c28293106c0a48adf15b6179c2088ac28293106c20b814904f62b6445f88c102e109ee0a486db0da609ec1a4863b09f109ee0a494370bbe106c20b83cd259217643b4834d03ca13fc20d80b5151e28cc54e81450c765184197833f0f424ab4554879504f6059c38945d9956e0a064598280879b106c20b86df28ca17641e687698c7648d2319d13f0436010c07f43cd86121b7c05a9465095e106c36d88c91f1a28cc991863b28c20cbc89684cb099e2b4c1e68ad500fe02fc07f45d9956e0a0645a81718c6627720a4d437083602d420b85d90dbe052456c8ab5117e230456e85e30bce1bdc18481e313ba2afc282817128ee2a9c19983610f2a4abc321864115362b240a9945482e3141455a81e306121bdc56e8a8d0db61764518833706c21e643ce87950f021da40b88a9b028a190c1748c39255e0aac0b28169154e2b441968271014e10e4264417181a21b6c2ec86df056e515417881430386087461c828102ce098c1968aa6829350dc2ef841b082e1b6c0f284af02920c249778ab71576520c0f6813f282a2a8a0a4d4370bbe22ec0a481ed289a02d40f6813f02e2105c20d87850dea13fc2ec88a928c622b440588b091531bd427f88a9115e202e3218333227905c60b88b5a8f0b12bc37a81e5156e2aec455944f28a1052645d84af286e106c20b93f90bce511425786f509fe1764463834d27c628944438885028a) (ReplayFast.packedGroup 6 0x2fdc61e922d00722e7c6218247088a084466787510d1e1f363f984d4805315942a883b1075e0e8c3f68029175a33846149379007a1f34679910f00c614e429b87a30f5a1ebc3a983bd19da1fac5ff804102360f2401340298aca140427f8029171600f43e68ba908962e1c87b87a90fe211143d28bb28f9b140428187cc805315940148c4b18391f3630387cd07091e9634784d4805315942989379187a12240148c25007a14c461e848900c60e143d687a50ea61f245dc8bdb294e1fac120918317f92ee601f80830a0a13fc07384250bf6320a014c0630a7214dc2a8850109fa140c30384290fae453c3d4910f21ee45b4014803d17ce2f141898c21013a1014041802701f204523f6c5650abe154429885010a06339c6188bb919fe30f401e848919ee181c88787cda30210a23e3c097013a432a1dec5050a0216741de47b98f8e301c3dc8cdb00760ec41d783a3177a3404674857d00c630f42448cfb16de1f5c3d4910f0aba30d412f92b28f731f1c60387b9177a0ed4680850109fe1fb4223845919322f8a3dcc7c7180e1f345f187b91a021fb63f68d0d0a0a14041eb844719e233ec2ce83bd218a2dba3dcc7cd17c61f1c60380450fda3434282850109fe0ea4674950907ae33c42ce83bd0f821ee43a987c9084a039ca5c824104be30d43e8c55726991f363e38c07191a1f343e84c999a0e33ec0c58b6f0fde135a3e8c7c7180e1fb4686850509fe1f42646c50109fe1f5c3f88b6f19f61134683818b09ad2dbe2808503021e10aa3f6c5050a0213fc1f18be307be0f546838cf10316024c26b83bf0f5e1fb23e3cb6f19b6013c3e38cf12a1e1c742308d0119323434a8383a907c62ef46748be3292a024c12f8c8d186a03cc01a80ae99332dbc66d87c719e21414280859d077a1ef43eb950f0fda13fc23384551a0e33ec26a91a70d2a32641648cb8aa1f141428087af077a0efc2ce80931a1a0f8c5f1550d8236009aa85c40d16854a3e38285168f8f2dbc66d845519f64a3c686850509fe0f5c5f187c70fa354243e88424aa1317ec64647d181e632323e3c5010f8e1f443e987531786326416690fb18694a3e5b783d519b52dbe5b7950717792dbea848c35007a15741d18ce9251e09045b75509aa0e2ef41d18ce904be4a3aa83c3b1076a336c2308d00a6eb183c1574bc98e060daa1e1c59d0785042e2ae8bc88213042c084810d26e91da63b48c532195437e25890deaa0b12c42fa54ff80da53faa81c3490d7d5406369840c882f105c85d4d119a2208faa7fc587073912663268498a9eb53d414454fd8a7614cc2c943a5874a35a295ac55b256953ee00d80db047a435aa7cc61d0c321ba2a7bc6490dd2187424d54f581b609caa79d17f0afa236c03690d68f9715fc11e46138f961e9a308c6130c221ba2a38c67728e153c609b813d233d329e19b9306994b329c65281d4a9df157c2c654ed8f320a2c92c54eb8c8212a4330523b83ea48ea275c4eb0a2d53a60e5840ca9cf30543db8c0aa9cb0a8c9114487828e12a4243525983c24962895c3092255538e2e2920b0161123e24794e180d60e7aa6fc13d018606aaa6ec5850dd1536e99f858ca9b3532c2ca54d78afe0982582cb05206553567dd94d39f7a1a3c7df54d1a45a0a342f98b18a99f4aac013919f00c20a32a66c37f06f6151429b85d707cd532e13094c98afe1632a63c57d0b1953162ee8808a98714f446d54c185c60b6c30b82c4a97f14c429d85d6a97b021402e8063081952ee1cf8067219552e60318084a96f16a42eb54b589ea1afaa59c6db29631b3c300519582524652a57c5890b1619c209ac10f21cd04be09a8005025d52b62be8590a9570944a535001821e043480054a98316063c7394a4d86662932861c02d218530160198c04a86716eca1953f98cea4fe259ec1e1167951f6324947ca4f31c0c93c54558c9651529b9c30326e5529e2ab934e890b19e424254098ca250229e0c587278149ce33d927287fb14141fe5305811e4c1285bd24f216d4f0e03193c2a6bf00ec65545838b064d7aa52c9b105ea00fc43954a3848a296aa50c49b0969527e7b682451e55527637a8512a937005400e8086a933008404354978086521aa4ac063010d524e2bc85630b21524600b801f010d523e03193268477018411d548d8db61b7c24d948b83861312a44c18b0266003405654878ad6086aa42c307142945260fa9148a907295c4d7830914c14e2e9c58ab4a8ff01e40b14cb783c632da623c095188d27964f28ab6801f016c0074d5384a6354a11dc583047551de40d946f8c0e18baa31d46f28c6359aa37d463074635a2a31c3ab07623f32a30d44d16a9514e7a88d63048e3be2a28cd531a7a09146b1544f9ade3d5c1238f00a89b0ed41d78d66a6372bbc45d81032636236aa1ec2fd13bd50e66b783b11fa14db6759815920412cce599936ca86f024496c47218e420832a1ac0391a5948362cf8091241a02baa19c555228d4db636d86d30c764db293dcfb11f660e9c6b14b79a4f63f5251fcb79147d4ffe1018217004d2bfe1818afea7574b249d589cca7f30cfc19553bda87212d251fcf4b147d2c5637b93bd06c927969fc8a3293c70bf418489e491ef4c0c58a830913c5106e20d88f6a60f05a4267930696730cfc9ff4b299672107459454279ac60ec47d84b338ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d149448986887f10fc32448a789fe141421c8503168a01e42be8b11114e19263248150914f13fc282843911fa23ec2818b45130e00a433b854f16220f2c4534b118866261a21ccb11130e10cc21c4b4d969a332c1d18ce0969b0ea41d78cbc8bd7179c9ef4439930e0f1421c850309fe17aa21cc0290afa0e7c03384389623261c1e28b10966f2cdc66583b117592cde1da83af173d10e621c90ca9623261c27182309493125424981cb0dbe1032506c30321bd13ae38084ea930f1fb403c80290a0a1404281898709d2145c28c86d30e0a06ec2c6857d0932542a4c3c079037a13a428c47ed89fe140456847b9880e102436f86458396126a2f5c407227a179c4c3842116d1123620384090db648ca118c4c109861b6c920421382fa191203cc7b90426127401485050a0213fc3f68a49169a28345b9807914f6123420484890461123627f85010a0a2d340de80d9131a108403a8b71091a0c249418b36846313fc28089090a0a2d34485849d0d8a1024865848b0db617ac98a82310c462c441558b438bea434c9b94a498052084c3dc87ed0a0a13fc52488fb11fa10cc27184c30982070c36c8677163b15f424d4a4984261fb452490cb080e071424484e30985292610987ed0db610cc45347ed8a0613fc3dc8ac88873140c27f89010a0a2d142808b6112061b6c98a8439114d1ee627484b30fda084c9888213238a47bc259849d0d9614140d7850316922c7459289fb061244ec246833300ea2d2c8f089788cef19dc33d854e8f4b179c86546b98ab61a4ca3742138a0a140c35c87a5078a084c5a18b4909fe2d148f78b25093a00a43dc86cb09fa06bc5248b4b13f60c24246913b07621a4466783d51a052d0e3d283c50d72084c01487b90a06141427f8b4523de2c9424e86cb09fa06bc5a48a4913f62d2c184869322751ae625986b90f4a0f1428284ff16ad1ae601487a50966084c35c49ff8dfe51d235cc4ff078a14141bf83cb11f62dbc24e86c5086627fc03c8a7304622c2c18190df091a1ae44be8071025211d41eb80fe949347443808673037e51d4a6d46b98d9606bc0da86c50d711e9610987ed09661e92523c55926951e96282850109fe2d3410987ed093a00a45068a4709fe14045b9807914f60dfc2828b4d078e24245b781af0d8a2d0c5ba823116220c0c86f848d131a01c43d29275244a2cdc4b38a488f4b0f7407f407980f21e925a1c4ff0a0214148dd8b4c948f2dc49ef858d084215f44c687ef81b210323f6c5010a0613fc5b091ef16621fb45b192a5130a281c5b2849d061201d424647ed8a06140427f8b6123de2cc42828b43093a1b2c0d78b650842281c4c2830923c244ec2468b6700e20cdc9128a4684271414280850309fe084c1ed83d90fda2d0c5b085150fde2d8c21089ef13091fbe28085030a0a436c5a147ed8a0a140c27f84df078a2d123d2c30b0919084e1e9821307b233541ed8bd50f4a00a428285030b1a16542b8857d0afe090465e8c430756016c5cf839304be1ecc60b8753294d1e9610983d307b20f6c27187a50fda02d463c47ed8a2a48a23d2c49d0f72141428084ff169a33545ea81b50d8a49d45b98b3718f2436c07986ff131a2dd407f8691141a01c418491ae8c274f7c2c6857d0819084e25983b10a0213fc2718a0d12121fb410980a507b20f441bf849d00522dcc309848d24ea0c2459b448d8d9606bc0da86c521c1100e36f84030935084e222845d0f7215641ed848d04261f5c3d490f7221e00dc5e0448d8fda138c3dc855900522ff401d90f70f5a1d4c3f58c250f4a0dfc10183d909d213dc309848d0bce52c23d2c5050a0213fc3d246138b1a4f7c5b7857d0fdd12365bf8b8109fa184c073848c96ff122c1d18cdc891b179c3f7848d0dd1184e2fb850509fe443c3098424891b1c1c246840527412dbe2bd86490a9d1fbea7493d08fdb0f2c282850109fe0f1c3d2c4b31699123e02480c4886301048fe43bd8b5216ac2604029870e00a43dc42138a02140c30384288053157c0148cd5042632f41d48ccb08621d243a8874d0f5e1f3c40983bd1982123c5ea87a5084217143478ba88f4b141427f87a4891f141427f848f0f4b2e1c212448f81e631e2218c55f19aa159460b87eb17ee1174667843108963312218c5010a06181c21887ef085110c628084ff0f49084e0148565182e123c662821317ee2dbc61187da842700a42478cc50abe33542b28c170aa22dfc5cf802f08622f545c5806d1886091c10986070a02140c3f64ba987b6333a218c02f0c0e140428180ef21f61d243a887d30e4a10c400680ae971700bc3038551008e2ecc8fb4b7f8c0e157c66a8565182e2dfc29c85370a0213f4281937900c601045c58bd51772009c08384310faa1eec1de8cc1080a2ea408a4bb980c602e44b14bb38a7214dc28085030f5e1f4c1de84311982041c04e80269717181c280850321f61d243f6c7d30851123e2af802919aa159460b8b7f0a7214dc2a8853109fa123c3f68ccb076a2e7c0318b8b17ee010408d8027011a2ecc5ea803521f631143a8874d19821c9440980a7015e3184210910c9767289c5d4c0f912c52e2e0148565182e1fac2b28029182e00e42af8cd50fda332c3a6881317164ad432b8c9e971700a42af8cd50aa214b42e18b878bf631e23f6c5510a62140427f844b0912) (ReplayFast.packedGroup 6 0x4a32530c4d31961295e05a8b9a864345d42a785ad0d810bb61768320949b03cc6ee4a3b8d9e188a4fbc9af14ba295c50f8a6114c612bc9f1440193ee100451d8337164110061988a4c85d30ba42004bb3a766272a5d6c3c721952eae55c938115bd2ea68b6803724552e8e2d68ba2974b3da413c8f8884cf0c445dd826697474b14137809f05192e7e079803501264b625cdc0d705192e2e06c87a4970f174c3004b818b5a4c3a5bfd3ad00ee01d44d747658eca1db41534b758a7a2dce29a858c96e30104030825d010d2da6114828c8cc31904252866096cf179c1cb840c8ed309b406e8768800f155c12182790bf6001a5b2c27926892d8e4138b618ea6083a5abc35906aa261a5a9c1cd03a206fc0e3835906aa261c6524221820a07f4304810d100a1c3411092fc969f142c9034b4d8a7a14d42c94b4981ae471a5a3c61b05892d1606b930b166f1c1495283e50c012cc62098a0282ef05dc21d84c286330c641624a19962e2862592c0412a191d0e1a881450e852c7e0e1832886c71bc40b484d106c52c46383836a960319e49f54ac7868645e2463c26d013e231a123c245048e358a524cd531ea126162ab8984948b087c9f64a0782264dd24fdc6df04760bd24f8c5410a7216324f0c9ed082627d24c3c6c925a5261601a8c6292a314ec299858c92130d6c38285e90dd10ad615a82ee92031bdc0a3938329d523ee0fe805702b24a623f4c0ed015d1f7e2ab8b9d294d1b2e3f486e70dae1f7c3008c77193a1b2c1ac82990fdb2a7417d89ca8d971af41ab835906b60d545428a970d960b9c137826d1926150c5d247e998ee4b1c36587df86b20d6c1aa8cba8f731b9c0e890ca8d971af413c8c5e8d930d749d546c583c6079c4924699a95237340c68df48a43074c28381c10a1a1482294c04d228510fe080843e844b0894616848319ca0eac99b8bb48a4304044bf443f8c0225fa007c1fd001d089621f82250a4233441eb8cef0a1a120c67283f507c6341464385fb1581120e285850d0c8910fe2908cd1044a0f8c9844225844a312c66842258a1a08945da937919ca10fc5ee8cef03a607041fa8483020214a232dc41d158114a62868950890703cc643443f97ba00d424183d518d234142ab90fb0122141c28687510e9a1c9440980af221a039c2fb897e87430974979422597ba0894684855b087e33bc294848318d20e8462a443f844a34242ad8bdd087e14a61288c86887f024c01a82110ea21c9405783a181da321a112cbdd006a07ec643825101da08946728375074233bc049852919a202bc32d843e8743120c6348c550aba155c66883d51a090896128865b006a142c28683a118a21a64677848318d209e411246998d3214a4668469981260ddc076865b006a07ec057843f8e3a1c3421f846b1805196e285850d00ae01648f245298a1614341d3864519c9148628683a3076233949bc8bb48a07156c5d1946e887f043c0868c951a1633d2132c607085d0896048843f0a4614841128264887f084411887490a5243241324231973608420dac4d303be20f20d7c1bb226501e63f487de8053140403c8505157a08c426f91ef087e12741188079005218943658505035e06d436285030966117c5a48b2513f60c24a07865b0c8b15f41cc443f846200a4322843f09be192628c81b908a6192221fc0290c8a119428280790a0208c428f8b270052189436481af0d8a1464999851703ea27f452287050e0225ec5a88b4f16a60a8c184833706ca10fc34c4649898a1b3c28b443982f610e2322c079166e4de45a6423180f2141427f8abe80f308c403c84e324890e560f9836880f31fb42808503158e08c438286d1005201e42598645169a0e542c646458966114c2328649092d10fe01486250d9606bc36285fb087d18f6274856d83ea146227ec4fd06120bf44f044fd93e20c0c580444f8c8a1032118c0290c6e113c2718230889f08c448088fb0052140427e84ff12162424227845b14920e5403c93150a9e15b436c86e3130e536a2b6c4970396073486585b30dd108c601489010f720e542b688fb09fe140411889090c6e242c1e3863d0a9d1ee6014863711f62404118850109fe01e42b68909121600a498a840d03960f1c2a7864d163e12622b6c8fb09fe1404118890912162404014856d130a1ee4203861526292616014863711f608c42b684ff0a0224244859315140d15b6014856d1309281e27f823111f6140448083951212242c01490cb01b226342108b710ac2153c4c3c5cd21b508c648083c5086608c24c2c56707cd25e61e29242920325e447d84ff0a062404481850116c200a44c39471078a08c422983e70ace4c549208984930f140427f850316c20f1428084ff0a062d842be848c930b19dc2a783cf098d25e647d850309fe14042718b6091f713a428b84b30a2e12748f791b1005218943658501035e06d43628503262626145988a0700ea2d94184940e914f15f461e465b87620eac65e443f86ca2eac32d40798ac200a603c89870052506403c8987005210fc36884dd24ba19260dd8518887f01e401489870a0a140c21f84dd0a2e146438281f5168e10844bc443f80524c4c4c3443982ee009a014c98700f200a4282850309fe10e45a288fb11fa192427184330c9a19dc21f854f07961302324c07909fe141421c88a70a06)) (q (ReplayFast.packedGroup 6 0x134c43188991112224444781e506a6051c320827a8aeb0df436c83810386126c0dc86cf0cca189423783fd093e22d48ce83370ffa218c44c8891105a0c2497f449f865e0db21c7c32518520c9a13dc5e1177d08061bd837f07020ff4332866b0cd2199c26088ed121a224c43c833b0d3e04ac82a905720b2453c21741918c4a13dc1c78c030dde11bc2a485370a8a14fca2d88bd03ca19a428987fb10461a5c2dd827a822700840898c03027e08041c78ea705aa06421c7cc03099a22f2100c2011806152429b80250a8a14fc1bf838128b6233445e84cd1da63b2c7438e970c1e0e3c1848e6b10a609c2100cc03059e06461bd88bd099a1dd475a402188de116c01041138c4a143c1c0849f08c6064419782cb0402243c7698e8702260ff433487d90c190ff623781b5107a079443142018dde11bc1be837f0702493c26081c30db2199424d82f3036a224444588631132051c320830303ca50b20c8c6ef0a1e0df41bf838103223a8474f8bf11d463a9c269889510c6493c26081e502ca070c0e286d90cca1b6c24d840f11220ff444741918dde189428784ff08de0dec1be837f07021c244878ed31d6a3b2c7608191061e15d4431889303ca19a428987f90ff6208c10086968aeb0df4760837f1d960dec75a83811da61bbc31284ff08de077c28987fd0ff21fec416882304021a5c36386690cb22432100cc010d1216742aa8c4b1c920b3c743820113a615cc2ba880883230dec287890f1d6a1bbc312846f004a151443a886f111a23b40f28169066e21dc42987fb04ea1cf44118e6b03221d8c66248758a1e243c1bd8eb5004a1514199885304ea39ac1888e87059e1dd66258e488e130dfc1c08213249e13040dc86cf0eea0ccc3844775911a0cdc384c36d1169127e010846f86fa0e0424e8c9d08de517c24a86d10376146c643446f993a12746188c9d093a127c5e789030e1222d42a2853f0a6e152443a837b06fe0e04448846d08de241431d82d905ae0b441848907066e403c8088ffb202e3c3c3ba9012979f129c2528880893f152429b85450a7e127c5e74cc58d2e19ac33488ec99830d341a9885311ad176e2ed85dd197723f460e88d6997313b44474c9d89d2321e64384ad0962244a643c87b095622025e7c4ad10e91a6e33486f10d352dc6934926093af0e8c8444775807a15745e791a68ecf1d9c12782491dd51d9e78082451ead0eee2ae940487230b9c5038775217e089a1c7c11306220ac43b3916a812b02ac9094087a8ee2052010c0870042097c6464087991a0064a4c4021812a3234010801906fa021c120838f193e3cda1c7c3a3012b0dec1c7907507763cac64e846906f607ec64680210032275c75980950e924a9c1208086812b0e041bd906b0226183c1bf906906fa418c012854506e204143e982b1085a0c3c1c8870d012a09cc7c8438f87020dec83583bb1e560dfc834837d20c632341b8855b071e3acc8108c87041e2dc4a4f4c8787020dec8358c8d0e92041450382e716e23db23a3c1fb0e8d0eee1bd837106fa418c1bf9069070241ac7959003197241d41c783bb1d651d1e01a809323f10eee1bd82c9190d0e3e303855b03f600e43f5810f0e921d4c3e9842d085e0e3c1c8874707761c3265cc2cb06f6321e8299021191a008400c8c87010532761bd837d193a3cac1d18f36993b3274646802106f600641bf8381010e090465c906920d612e42368cbb08dd32f63d78ba699770b4416b900320a62f0c30781130fb61df43a982b1041a083c1878311006a155c7c88e1b170241ca643cfd1072a321a65ccc8d003200840438cb18482327e2ae92d4993b0dec1be90710746421a64ac02f192932662ce8c958aae2e741084c938dde1e12646c37b06fa2d52643c35f116908f612d823c963f0acc17882ef0db22c7a091d3bf0486048a113c577044d320e5f0890491cf239c5f0890691ff31dc383938524f2218420cc41911fd31a62e9837b06fe31a263cc63b0d7d31de1be837f180d214e429836f11692d162f48b44921f2254487889a98d313d41f34c63966646fa630cac7110d22e6563888a90a722d44298c1d1172152429b85450a7e457c20c945698bf0cec8ae4c5186fa0e040a2814711c2310e5f08902986b0cec588485b901a190c320885790ae2f8442d4c3186f60e0409f846e921f243c48a4c2d91162f844484c2983721b3c1b6490f899e243a612d2790bad225644a84d109a6242a44ac895099a224a611c2b305b930868f3802506f600641bf80c507d130762f9837d06fe038c2074c17838606ec0d3427b86f609ea603c5e7080d300e0b9924e97ff3a8475384b91d4505b60b68137034d2ff632083090a9a4be432e4bf783de0d0c0d34be7a90627da5f1d0b924992f06199866b23852eee9e582e2948b29145e08bbb29fe42e4a15924697bb2b6c5edcae327c628d25eac06324912f1629685c2978348b49268cc88d5b4934993828c8d4b1ab435286e8977b159c1904bbb948a018c9269327051a035c0444a45948a02225dcc6010afa464217bc2b305ed2ed620e8a5e948b4f0403185950afa4de45da859321761bac36887050dfe1c1c92480d9020207b4a529447106e27dc5dc8ab913822a145228a9697730a445488a23151a49c49f140a5814a0f425dac5e7291d169e2d385a90dd12c8625781450606) (ReplayFast.packedGroup 6 0x432a282c86b0a0a238a270c70109c1127e24f8209040618ec16e4537899e2002282c2fb05fa21fa24fc865119e127c104820311960c2428282db066e04fc4424505891a08141038af11f5d127e4598395093d13fe102801715ed0db60dd836c80ef01dc44f449fa2ba22fc20f8850891b228c237d2ab040a081c872853927bd06be17882ef0da206ba20dc6d90da20ceca3c8328883315fc12e9186881f122491643fd86520c942da92f687f753ac97c84868197128c06543818bd227ea042c04501090dfe5aa83af06fd003e2bb800e86ff0ed41d48d9e86fb1a648cd437b82a619449e8925286e305640ae8d6e86a70a6c6b1427b9afe0e8c6c0420184ba16420d9c2471491064e36d86ba83231bbc28941858c860bf432e41658db21aea0b0cb330c0104b63798a0c82272ccc5cd40199b5231a400c40e9868a1aea066c6f510ed032e0a39318804b035c5b44021860e4f8a00cc0210032152429b85450a7e515a00cc019004a36a2063c33d24950096012944323ce213a012c0e718ee105465c8c208033008400c89151106076448c888309d203a4610891710c2044c23791ef116a0c24a7694e48033008400c887b1226009442e80cb11ae033447e80d10bc2031a066c37d06fe44f2065c02510ba1bb40ec8c51109611bc1b8837d06fe0e0460e885311fa0cdc18480c90a0a4f243cc879d0f2a01c4145873f0f261e2498c812b025a032c48885db018e06cc066871d02c2242c10984e3098223bc92786d9255e070c24d864112050586268910b182a0652065c853066e06041bf8381236e098c07f91ed015623bc109890f2372242a012cc5108de009406385db122231dc47e85e111ae214c19b830900ea4f22064c30927d1031e37681d918a233041be837f0702031c48584e3249e13040b281c30db2199424d93a71205031e37681d918a233041be83810a0219a40b481b72752203447086411885009606580c9197500660c080250032031c06284e901d34a94a6640c786f60dfc27483e8812b1c14300402190ce23440b08021012a031c45a80e91179055615582de82870cd48c940e988de134c37781df0a261fec39e837b06fe0e042718475249e1304094816503721b3c24f8192818f11bc26986ef03be144c3fd873d06f60dfc1c093e30612243410984e311e2465423a409588de134c37781df0a26200c3cf87fb10461fe43f383710cd205a48858191025604b404a88b5069a0cdc9f191f50f0a1a74184884d04f64c1407494e6812b031c19784d30dde11bc0ef85130ff6208c334869d0b7605a404a8784818f0d74429819109a619a423786ef03be144c3fc87e702d212ec1fd820106ba214c063839510a9031e095846f09a61bbc0ef85130ff21e243fe882d100613fc1be838106a6031c4dc87430286051c0aa8185085a1f6c3be8a0724c20ff48aa86d10d9e126c33388de87fb0df41c08856818f0344063837d06fe0e54204885887f7152429b85450a7e516213dc46f03be144c40184ff06fa0e044dc8743028e320c47241918a9214dc2a2853f28b21bbc269816908de077c28987fb0e7a329c42993070cd222d41978191040311bc0ef8513100613fc4528353019226e43a1814728cd06460c883951622217a0c8c46f0dde144c3ff84ff06fa0e041ca885506a6177442d416180420dec1c081610322218a0b0c02106f60e040b08191113105860f288d10dde008428784ff08de0dec1be837f0702058439a828b0fba1ff428984cb08ea04fc20788950426493c260848d111a070c36c888f255e126c1fd848711210586468802106f60df41c0816117c208040c8850f08de22440a3928d00e212d464642018612318445a416182c20c0c45c841a82c30794377846f06f60e040b084750996144c3fe882d040105862378129027e05840a2888a84031bbc23785f506f60e044458191827e13dc23a41858c16189c32e411386fa0e040a3814511cd00861bd837f0226008427b83e9018253344308c770831008608989191106189444d8021030a22d447f94cc830b1bd40f2846f06fa0e0418481850cba4bfc32188e6830b11bc41888330ffe1e7c43b83610f860cc447941138c4a0644010811310a60614443846f06fe0e0419b93e309a60ff418486650cd2130443c418586fe0e0444c833709a60ff4332866909822432089c1130322008437786250a1e11bc1bf838104f613044878185116a3d2c8ce87fd0ff6200c41688230f3e080444c890d066e1a6a100c46f0402218c20783090cb9080619b93e70d360c2443c418587020dfc26086ef0c4a13fc2378201065e15d43688707030a220443c886310d221f43348877066a0d4c2ee87f910121904321866710d90616383832f07020dfc26086ef09fe11bc2a485370a8a14fc0f285130ff2183419a818528b211bc0f285130ffa20b432c865e8ccf0df41c08be1115a23aa32cc6d10606055432c88d5115a234a32cc6d108de0d4c4dc80c701a242c447488ad11b9183644c88891126225c20783530cd253122bac8870c4a080419780250a8a0cd41b68271116206e4195427b8a1e09ec927890f10ce189433283fd065e1b3c377846f03ca144c3fe882d0aea0cdc1b588b48aeb11bc44c8659081f0df41c086410c8630b213dc6db0cca1b6437784ff06fa0dfc1c081650386071424d840f0aea))) (q (q (ReplayFast.packedGroup 6 0x19cc1e8487d90fa107c9ce490386be2c22423c03305ce211a47fc677098d021e2a9868f010e1b1a47ec59d06ee154c3039119222523ce2a988f18d1e1b1c57d863091df3ed42978fb691db043c0c58033112a1ca409948eb8c0e28e2444cff11fd23f8c7ab8fef11123fca474cadd095a273a473cfdf1eb6528c7de488983fa14ba403c10107da034c3e1843b07a114be2a9859d06ee12e430388070a5e1eec3eb8888801f0ea42ce810f06ee3bac6f68f49012600cc3038553001d239672383a91c81238e1aa87070e89237e9f18ada91a3379c78d818b1c751d1e7ab8ff31e023f6c6fd8fe30ab60dd402d87468f6b04041f080b908e2047c013474182f20ede0ba8026871b158c140804511a10a062f3828081a31264465401f91c2007c09c806100be0e0c0388029089a0f842718459092a04040eb81f3069a29cc068841321ae29f21a6c41114d626d453886fd11be29d2068ca2114da29944db8a7314f229ec1a684a7028e03441c68169076e1ed43a048e19282105420f8a728fd300ac3f444918922487246fc1e3061223761fd83ab1089235e28c851703764a8a46ad31b28c5234e86d83dd171523463f794bc919f2164331436d85660cec1b648cd84d205e48f886c09197158c2c948c78abe52b245fc699051d22f6034806503a9020630380809173065c0ea48b58bce432c2059448916312bc37a85f521ba2c82456c0a303a906d63358335036922ae78d83e11e211cde2ab820e8383070439b4851838221422c0c1c10b01169e0e085a68d4b070435242ed83820bb2452c1c1118d228e0e08b46913f0704a7b48998382536a44bc1c1144d222e0e094f88c230704308486d838234423a2c1c1267d186e0e0861a8b2f07042cb411f8382047a374c1c124091b960e087448dab07048564521838243d2286c1c1224d04560e081148a17070437441d58382075209cc1ed0271141e78682e71dd5120e0e0886d073910fe2fd8890844b003400280ae83830704241850b0a1a0e8c1d78cc922ce338a0e4c06104ba474a0e0c1c9044a07041ef86e50daa18040e4822503820f8429041d3a242444a0e0c43f1986222c5eb848321fe32fc1fa81d30a0e0704286810118f603cc0b8897c9117226437286d50c02335c44585fb18f5222e286848321fe32fc21f8cc307ea2b0221fc88b039208941ec86e503a61b5428381c10a1a10fa2c7c53d0b1d120e24185070a16459c44b44838a0e142c25a83b50905222e0e483db0449120e241888a8b1f14d42c7489b8b9a180244cc1c907ca089244bca09175d22563d787d318c91b8601782530a05142687b87a3020a043430493590ab243dc1ff87a906064b0a0e4d167039108f61738a06839f15fc11e41c983a6073c283850b038207245048ca50a121b840e782f50daa070489989869117222c67148938d922ca2447c0c1226d1426284825d111d14262848a669123094464a45098ac21422447c21d111631341da8b8e8a13132c29a85630a11223601a92b491170eac1d48bae91130f0c443c00d04c922162ad91849107182403b48818c5e14b4863487f927624cc266893490fb2d6420a899690f704fc5fb450988ee1424236487983c6259232cc9e913460ccc4d2441b866644b2190c1730cb20e24190436d883622b417986cf06d921de2e685d10a9d21d60f186f7279921461aa870729f113fe942883684cf18242a986910b3e18bc40f90c9020a099a040c10f085901de2ac868f17e60e1200bc4ff10a2090403b848d09fe214414980170482007c10182050102514227fc89f003e080c27f486589524aa23cbc4d10f2d139e273817310c921be2af85d690db01ac99240e98e0618ec074486b83da030427b8855034921a619d921690cf029c2db827090cb07b48ab486381c2009a39bc32d03aa0a0c39b479782d245dc3cb93e8810b4f0420594fe8017018c04240018002002c09847658eca4d12404c10f085d14e62a085390b2501be2a0857f0afa01bc0134213a4fa0f6c10941918cd2133440487f90321218626e84b30a3606ec92e42018afe08022c0c58129b90c8627b81730cb20f1406183e880330064190485f80322ef242ec01924a1216e00c8b248cef006433b485980322dba21cc0190871215e00c94ce817b006405e485580324852429c019295d213e00c94f0909b006486c484b803233e2424c01927fd20f600c8a2e9067006456a483180322752411c019262904e600c8138901b006499647d980324ca23e1c01924d9165e00c85968f0b00648ba477d803227723bac01921a91d8e00c88488ce300643384743803242f20a6c01902991c2600c90b4804f0064013454f8032153a363c68f0b891b16421868f0e461c9c40d88190c5e14b441d46c3a4de0904a48466783be199a32fc5350cbd1a7e0ef8c9286c70cdc1b142478486091a330c6f30cc1042e01e810a8bc315849ef454b8a9617822eec4350bb90b062a582c08d3b03845b3431982420c620f5c1eb0d890ad628389088297052c15a469b89c651c234cc01904ee12348cf469780665222344c2ff2845199e3778a888ccb152c551465f8a7a22aa32ec4a70d85196627190b68c1b00d4a1b460b86123d822f0c64b1669177629e94728583192c16045db83b243b22bac2fb255915260d98ee51df2093469e454589f64d24940453f81b2) (ReplayFast.packedGroup 6 0x1254472843b14123afc6ee92211cb208343a487510eaa1c94635893304ee219c76447678752391a21dc453092a1d9c229849508ca10ec1ea84c314121de675f8ec91db23b441fa84b915791d9e07382410aae2824332cddd18aa39a221dcedb07523b0a19cc0e7047a0d3412087670ef20ce43c8855b0cca0fb410787490e9a204c3e9843b1062378462a8e6c906317ec88686c71cd510ee10380a709021c2425b8107087609947698ed50f6717ec36346658ef21d9c19c87910ab60d3411e825f04824de407b80b901f2199410787490eaa1ecc170820910621c2408e81d48f671af45fc8f9d17d5199607c80b901ee01f412e8563008a081c96887090f6a477c41e81d5029a04743d98b9b0cca1e123d9d2f70a7612d4952858c8f23039c11e834d04ba097c12093791c92392c7208e3317ca17ec0fe805b0aee4bc471a82070f22371c07b80b907ae03e43848e43023e14bc7224791840e039c12080ab07da2f4c05384810b6e09dc38487b304e90ce63bc8767069a039c11e825d04be09049bc83e307aa4d2449a8e491c82371c7198e4301261efc3ae8791044e31ac17382771c7209e471a85ad284a38f41af818f06711efe1fa87bf077e0ea425c8e47088e391249ac55b041e1d243a887550e4a24d475d8dd91caa00d462a80af18d6399c046827724c924d62ad820f0ea21c944998dc91bae377c3a7881b0e921ebc3aa855b07ea311c6e5822718d60b9c6e789350b5a09dca1286310d26374a49acddf0cae377422384c31bb60c0c25c89fc926700d460a477981ce0d3412f824126f23934762877907c60f546f18ecf006a0fd404980af0e3a1c943d787510782226e29182108ef30d3412e8e5f26f23b142bb805b04be39343b380e7047a090477185fb000e39bc5e9820704ee1de4053848118a61c243d9c43b24f91de61a68241047a3b8c2fd825f1c9a501c7674767869a08f412e937907be11341f084e908b20f4c43984951412151e76d85fb0ecd08f61a6825d04be4de4022893500fa08f41ef846707c20f4c7408e371b9a261473c423d91361ecc230823d1eae0ea47aa423d88aa118412085630a8e26d4230845504821de41d48efd1fb23f842ad86070c5a207c41381050ea608f41088fa5006a082408c8df70172009a3bccf011fe63fa42ad875b8c0e278a2a3c56d0eb61de429d85430a8e163443b81390bc61b4437f849314123f6c7dc8fef1112089c18183cb134d1de64da8779044e3f6c32b8fe08ef315b417282e706061de47f78fa70412046409c8027059202e41ca8fc51bf6063c4d047798cae28247d68493041221623adc7790eb626d23bccff307523f823adc75b0ef2206c32b8f011fde3fa435c823d1f8a0b247d347b38482226c7278e771ce238dc741855b0f6615b49528835088e39ec30389f512660bf618182fd13c127d671b8e830ab6278e5b1862c8f671ecc22383a91cf91ece71b8e830aee016c73f824108e239ec3bb86070ab61ec41c9841307ea39e41ea80871d011ec63d987b10ea61f5c4f1489b88be11ac44d49e98106282402f849493c710b44e9c005042123be7d98f511f7a07f42bb8fbf11de3eea49ac935069a143c4bf801726f2158c022808321f2274c4ee89e30b9a178c36886ff149e21f473e8ff108ce11ac7f7868f1fe5278e287897f0b12005c2a788cf0a9628247dc841f124127762b18447096a4f0c36885e310b1274e87c804501060d34287897f002e4de42b1928316220d9c0dc85e313a6111c25a88592785274e2b1850f12fe162400b854f119e282473e8467225e3fbc93c9331099a21f249ac017069a4de42b18045126a274c4bf858913ba4a0c588836721f206e42f188cf0a9e282473e846708aa44bc7f78fe926620f4425c8fe293bb4de41a689d3136a25fc2c4825d0ac601144eac97f002e020c87c805f13aa0bd42a586d10bc6153a4ead32126064c7c49049d3869a4de4022851f09d2145c04186d10e0a4c8c4d189b59f720ea47d949a393022484210897d93c62c5c4fa489b913639f249ac017069a097412f93790ac6011422f846108b2111c7418e4f1cee39c471b8e7b03fa15dc49a91ef010643e44be858d0af64c8c4c3497d9cfe2fb474185890e0a14742f181b90a9e44bc1e882e11cf2186c29785fd1d0124d62308e711cee005c120856312fe24d4990928316220d9c25a81bb0bc6250642c849a926b156c91e82fd1267313c113434d869a02223b3cebf1cb23b6c7648edd1da215dc0fe88fc869b4de4945805f01a201842b1876707c60f841eb89330ada24d42358455069a2502444cfdb1eae15dc44449418b2628242b88888869b4a2c9bc805f01a2158c99b806100be164c2ca8a09016a15ec40e82f5069a20dc48b49358ece0f84499856d266e4a2c9bc805f01a201845048e471cfa3afc72c824314b524ce3b383e125164de402f80d11233165495284b48ecf4a2c9bc805f01a20174985876691370ea473b45e38bc6226a3b3d33700c212d45048a590ece245e7dc8f1904863da2068c56301a2164c223857b0935245640686009227435ca49828c922315b4044490fa8f62ad45188adb1392177c564434d869a2972483c90716ba10745ac490d9c5e0ea4711490b8066309c058400f9c8e3cdc79f800f1e8124262bb88fc920f104c2088b7a8b6716cc1e8490587da)) (q (ReplayFast.packedGroup 6 0x27f41848b2722be4cc405c870886f3427c1d4908284fb42341d490a484cb4de4132908f0752429a132c24104ca0de48424265897209942fd85572226204440c87af0ea60f0c001821084cb42441d490a88463061c088817b08aa11ac2338461047a0d34120937907c608c448688f101e627a4291893307ea1c748428cbd211d08c62ad88f10462195c70f8e2b1c4e0fd425c82650f821f6c44342658ab62d82118c2311c3a0ea471342318ab6181c316881f104e1f4c3a98211000a099425c8e2b075238820c3c11102f611542338461047a0d341209379030e156c118827d20f641e432b875a84fb156c1ea820f0e9e206c13a8657210e41fc41e908884eb18b4318860721021a3c841423186ea04440c3855b03f605ec22a846708c208f41a6825d048200a413a827d077a0f8c1d49095212633ac7b882311c490ef61d4909684fb156c1ea820f0e921d543e9827d07523ddc7918c6a84fb120425b927d18a609dc6358f771ee6181c23d842884eb156c2fd873717421d243a7874d0a5a16642cf87551036204c31686c70cae3dd484a8f9b18d6029c240827724fa09d20c3c11102f61154235823d069a0974120937904fa42147b7907d07ae0f54711909101e6529c00385fb0e921d440c38f9884fb05ec22a846b08c209f41bcc3a9214109f6088817b08d6118411e834d04ba09041d490991ef20f5c1ea8e2f215203cca5380070bf61d243a88f9f030f19943ef411182f611ac230834d04be4de413e9379069a097c0bd846108ce061c9bc834d04be05ec2308455022208f41bc8f371e6a3ccc32b860707aa3cec2fd862915f61b1a1bcc34d04be05ec23084550a8e0d3412f817b08c2044411e83a91e7e0f5441e8f46822305ec22a846b08ce118411e834d04ba097c9bc811104fa061c1f183791e6e3cec79a86570bf616742a9868f0c0e18a457d85be86f30f8c2a383a91e8e3bac0fe83398aee14ba088c17b08c20d3412f9379022237b41d48de8822305ec19c845508ce118411e834d04be4de408881879e8a0ea479c411180520ef479b8f3501e614441bc83f907ee181c32b81110faa1f4c3dd881f174e148c31641118c0e12e460c842904ca11fc23e81110b4a1f043fa8ba709aa135c2d0868d030e44c22d2c72704490de625c80f301260de21dec3bd0a8f0ea47a043bd812612e41d493b507ea0de61df87c10f7a1c9c3eb8778867311ac230834d04be4de413ecf3d07523d220bdc23d069a097412f824126f2151c22f8459088e19b40bd8ed71c8a3b1c2ad88f11bb60f8c3c88ed482f74de41a6824104be097411e854708be116422383390cda005c022827d1c9239047198e4d1c860fd40fe8577097214bc72583e31332371c079809312f61efc0bb84c3238a0ef43ae885d02f609d49e28c6a84fb4de41a6824104be097411e854708be1164223866d005224242dd83e303f60de44ea89e31d763b3c72a8bfb1bb2156c118c60700b615dc0798035111a083c30682310a061954329874904fa1a1c36685a51009278e25c89e31d8a378c4fac3f513d323c4291883093c7156c478820f1bae1d241fa89e893ab3b846ef8ecb0ab623c2484c1fb13aa278c7708edf1cb63b2c2fd890893c723944f18ee31d9a0fd425c820f0e9227a63d787d3110f221c1df49e38bf6021c76783f513c3444c860914493ab3b0c3c88eba8cdb158c1eb83d50cda3af47628ec1107a3b0a336c3750cda39247198e4d1c8a392c6e381fd00b615dc30385fb0aa61a3c07986c7222e4bc440888171c6a19963e98725014e0894332466d86ea19b42b885770b1a396c72f8e571cba1d9e2fb80868cdb23943b38ed31bbe00d433647678ece3b5c76a8ddb126b17eca53889ba2421b1a3b3c8e5113600d43b348e58aae156c771489b9bc6378441ec5fb010d1d9e3368de31bc21a3c281466d84221d4439287490fa607ec07980af044a023433288050c0e3b8c2fd87de8ccb14b42cc842f096e0f422a3c66d0cca08f41a6825d26f21d9c23283df07a60ea42a34767869a0ce4022876722be145c04186d10e0a4c8c4d14767869a097411e83390cda1d9c022856312fe162405a86010e0e05c44ea4767847a0d3412f824107c60f543b388e51136148c41e88f181e600d49eb893291cb0ea4764489b87ea20c441ec3a91bb920c60798093170624ca336c665067208f41a6825f04824de40228ebd1c8219b476284651d8220c41f183d51bae3aec079803512661c7439287af0ea2226c5d34831a6f23afc76085111d8617ec41884a5096227a428b88d70e0a282a418c981016a1804382923c8cdb0ce49bc8ebf0cca189432b84710cda13a491e46658672005c1a6825f26f2114c22686651d7e3b047628e410ab6195c4c082e10bee1624310887711e23b0a332c44d08a608f41a6825d04be09041d48edd1c8e3b6472c855b00b615dc4188a4d1bba4884332821104624f843a4875104ee063c3aa87251d4a089c49982e71d923a1418b8c5290630f8c1eb8edb1d921e462fd94068ef30894132443b84120b8219cc34d00fa4de4022833908be114c232856d087603dc1eb80f90f22070c26187790386130c1d48ec11d7a3aec28884b915a11e4624a8a091d7e2d4c76c8ed11d9207541fa84b9268e10e455e443b8672119422f856d08a60d34073825d04be09049bc88732692) (q (ReplayFast.packedGroup 6 0x158c02285a30a0a0bd41a6857b0c9621da2d1c3a1003e0f8c439856323c2174c1a688928a0b168c28288f510e20c0c46c45a3a6920f542b181390b420b842d082e306960c5c15c87c30152009a2d0c6370a7a151ea5f858c8a7b162443b4523803e022429183a1008a232c2bd89b1106d148e942859484fb107413e44e78cee13020c3c129030e003c95384d50e921e445d08755212641ec7b88e25213214b4087822717de0c0c44644d59c5a2e7c84b400f801e3d1a0c3c1871fc63c044c28ff088ff005c3a182f507f211f636886df0c0110ee00e8962887300cc398872526b90fe61a6805f01050fde2c68a090a82233c24c887321f10ef60228447096a126c9e1887301050e4e58b8f8514310bf617e8a191662104c1bccb2d05f62c3a17ec2fd12fa1d2c184841313bd0d3617a857b0b1909f62088b0c830f37ec1d48df681d705c420a8abe81a3512c4ab401fa6f2007c120928b00be034407583e1030e24640444275816a18020c3d337003e4de41d080b30752245a075d379003e0904945805f01a20e840759337030e245c13a84e9141109d61d0801f04824cdc0758187122e4de4945805f01a224445044187a5160e8400e801b022204a4022845f08b2111c1f688cb0a7614f42bd83d1136249f4a0f40eba6f2007c120928b07420174489801b02220f7c1ea9337016649940c38ef91bce3c54777803307ea03ac97341878072061c1218f671be23d3c1fa85a31061061e7da8df3015a3df41fa92c101d71edc62340b39e263d941218fb2803f007c1eb83d507a64cdc0888129030e189421d804507424de403882e104ea02d40758039021202cc3a8874d024a1cc4392881310ba219c13e8e130f66384213ed35d03164b9c7c540eb9e36379c78e855301e61b12059c03902121d243a887d30e621c9405980eb021e181c2818829085a4ad43769440816704cc879800d0166383213acef9015a26d42ad90e9088e043c7db423d816a0a3404a9136846312cc46b40f189361b4436c86df0dc6180444c40eba07e062c70640ad9f76062c6f9401fa66e007c0c383a102224de411880ad1e2a40dc7da81090ea21d34398872510261ecc81c83e31c1603cc34b40ad815a0f8c0758ee71ed61e447a840eb815a0f8c0fe857701e21d2408483a901d504262ad934c81e315dc0fe87d3075203ac0788447208e1e447dc40f18c4a23bc3c8904111d6412a075cf1d1e363c6429784471e2d02b61fa8375025203ac7738de711a23be40fe805b0aee00cc04980f3015a1c7438787af0e1a0e4c1df810f021a11e425b8f17199a3c22075c3f50052156c01c82110e921d443a787550f5e1cc4392881b047a024c5cf83c11f763d44638852d0d2e062c113862d01d603c408490e8847b1f4c70883a91c1e111c4758e0c846340a47898fb304fa2e7c1f18e08803f061c1d0811126f20f7c22683e108b2007c11890291e2638244c29030846308f41fa834d04ea08c21a6cf1d2082411c7b5855b0c0e11ec02d85770f620e4a13ac3f518161f043a987d104e9007e9bc825f25160174274801e830f4cdc08893790ac6061c1eb83d307aa0d3422f845306f20ef431b858d0bee4a3c9a3854f0b32178c368849314123c645d09046877b0f4c1ea8453008a117c1d093790a7615ec24983bd09020f4400d83f714123ee478c8f69208e001c7c443f78ada020a1dec04508be114c9bc857b092616242a083d3022204a432483bd0872131486886cf12fe139c9c28a09208a243ca2243bd80fa25fa1bcc45f07a64a2c00d88cb0a760f443248a58869b3c7c8268fbf1c2a413c07983398316155c9f041878222061c23283df07c23c7c8278e15207600e42ab8c45294d061e9bc81871f663efc22f83a91f71061e9bc8187207640a422f823d875240d20c3c11126f2061c11e845f08a60ce4789902b205e382401c810f012603cc05788950e390ce61fa823113d209d211ed0331e3e27d470a418782224de41c183e304fa0fd411e818708be111c78f904f208617ec2ab89e0830f0ea40c38453209108f6455823d209509f67899031047b00e42fd8c98830f0fd41d4903d208e45142fd87af1e32155c408911282234de40888187047a11842359049075240ca11ece8f1d36117c1d48e94830f044411e834d04be09049bc8187067209f423383d31d2109f674b902f08c209f219cc3391d2238ec1eb83d51ba224d474c433988c20ce41bc83a920520f5c1ea8e09126a40c21bcd03507ae0f547078935208d0ce613a8f12830f04441a6825f26f2061c7898e3b08c209d61d48f18830f044411e834d04824de42ad88f1030e09d42308467205e09f61d4904484eb37441f08e96830f04449bc818703f6099422a902b075240f2132ce9507523a3a0fdc461088e3a4a0c3c34d048208f42ad88f103f6044412e9379030e11847288e8f1ba215dc1f1852f1d31061e1a68241047a156c478811104ba4de40c383e31c1208c61d48e0e830f12e40fd818707523da419c9046830f156c81690310a2217ec347911309aa05ee3f98816822308f41a6824126f205ec230846708d611540888187046209942ad879104fa0de430384b9077a422432b8275103e209c3e9875313a610ba1dec4b907720fb412e83f5077a130c26081b903861b6436786db0a320bd4899860111250ef65a888f90276) (ReplayFast.packedGroup 6 0x3edc7388fbf0c0e043c55e4af19b0e094478c4021a88e2a440108a22957f1b0c5518abe95ab090410a8a66959f470488e8bd523a90be618282f913792afe4e48adb153615d410e821f23322a32361c6c30271274619889d0957b30dc3f54aa3a5d22b72544ca2d066e2b3a53ec137027a009a53dc6f70de22b8a53cc9cf066e267a396c72d221929d624e92a114c929ce1d58f2494e312d432893bc94d729ac55c8305139929ae1839370944f21545134a65a4e2505494d4a5b878e2e2a524d39f138102a60e180a90e850ff615983fc90a319fc52440fd818203f44284a4f87922e2a526d3d90969292626384450991221e0178e06833f067c4434a2f87c24a921bdc37b0969221e16488869417337c5054a278e820d2a510c4af23452866372924894174a1c4264a079abe0eac7cb49f593ea003a47cc8f921120ed46d548f9875223e24fdc46707d9275e4eb9065075241ca4ebc3af13ad27d68c4838c93c716d428549e1a90a27ca4efcfc1076635924eec01b22fd26b632c89ac93ab0eac7ef461f8c3e0b724e9cfb107463eca4dace7d1fa23fcc2848fa68ef711e47e88fd71f4612243bd8fce93633bdc77f877b1e0d1a8e07c86a282c31bfc0b049a382a2072c865497d8c9e0bca4bdc14525da4a72324c64924ad0c762fe831c918323041a5431d8c360c723ddc61b0f750c7630882e08147028c18e49358b2621642be88e322c6505c24d493389be476248cc3eb07e2137c24047d18c221f4248bc40d001d16e62dc854e922324441304913814609ca351c0f7022a1c2233ec5590aba50cc7a646798ac21a8c44c432d865a19e433e49118afe21b2487c55f29de52fc35786a711312436159834a9213194441947478e8e362a403c57d093114361ab850b0a1a201a482c13b004d23e61d58dbc8ef748d43bd92b691eb19e419648e7a0420ec46c348d78db2235a46ccb77024d05e69de93d107d102f60bc834a816f02dc05e48d78b72193a468d2e108e905e6163832d02f205d442448cb8ace478a45ac5d50b9e193a455c17503aa04741964895a20a48b2446c8671169221e196834a90e30f24865486b8da220ca42bc2550492355a428c1ed034920f6327850a8c93006c3244831a43615322d4c5a9100f19e42a7464980221922326cb4f0c9a153a3a5cb030e962cea402c1e512451f4644584748cfb19f42a747bf94de0fba3ddc88b024d1ede19f87b5970203fa327c64f0c96153a3d8cba305111de62d6854e8ebb1a9c357850a8eb71d6c6c883a31b1d1d6e1d583b120a11d2e18189f28e8f0ec481245ed8bda1e1424282728e1f2ccca3644919afa0ec4807406b80d61242386c1bf03a2040a381cd5d07623e1a374c10303a24c6a36ac45907d91b365bb94a08d6f0b34966469786d20dac0de92008d1b04dc3e1468781fa4d8a336c099018919962b591e28cab40c41d58d8a8ca702e44194649803a215a318d321082225b22f0c1c5037a069a100c55f040116be0de816c80d3026c03492368427026c2db8a6f04260f422d2c06329fe1ab22d1c6db0bc21aea2cbc00f0b2e49322d0c04105c5165e12e800f148a0e32291c3d7219501a604d86d5033601a42cb45078d521842282c04523f913560f9810087ef17f41fb44bf962216321fbc49f0b12157c2ff86e90a9d0ef608c8026874315943194367816a07140dc81010132179c45d800f07ce16bc9bc84bf291a05f495285e903924cdc8e385e523662ccc942944506960d9c0c38f0318963f4a1b3c8e71e09061e34786951f9503ae02e941c803f19c435b400f8a0a007c1d08563008a003c075818706ce261c588928321f206721b3d0f908fd061e07583e1001e148c00f83a101724a149528987268e052c3844177a1f20312088c3570572225c01340eb801e007c07583a10a0a04448af80d081d70e8400f8505001e04440bb40d181d603420bbc563008a43e423f898682234a144398987020f11f417a400f803e0e842b1800f020e0444439834d130d04460078563003e0e8402283f91345041e00785630b1a15ec2a0801f074201142d180b9109a261a007d15f001e0e544bf400f8742148c9fa83550ac616342d2874506ce007c8af857b0a8214ec2828241266e04449bc804502ee04041de87c307ee041c007810101a64d242a0853b07a60f4440384c4801f04a41f68465089a1d1c00781870bf613520bbc3a10a464fd403e83550ac616342d2874506ce168400f915f0af61504120933702224de402280ab07c20f5c07b80b90e12293c0838177023e2c8c28384b5029a126a283c57b0a822134094886b065e457c1aa87b5288a0cec16586311e8a141c94a8a9a8c6300e495387510e6204c4099830315f21a7c54d45a5a2be1b3c9c2897e8b430d5429d850509ea1c0c5e4938522661d1487c819d120914162d085d329de14141aa870317921a9c3a245058b42174c02285630742007c28285a387f2261a2d0c5630a8e044409485230a0a168c00b83df07c64cdc2b1853d0bfa17fc2d082e105c60aec30d834b038e06fc0d245a3802e0f7c2b1804506aa457c2a385ff0bfa14f442880830c22277423845058a0a4a149c281f306d253bc35794be8a0b0f8c439852300fa4cdc00f83a1022204a42b180450b461504104858d05de174c28245a387c621cc291807d266e007c1d081110252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36243478d8a876f158ca56432981ae5122193c327065209a41db4a0b94162c6c19a8b408a6b150c29a4a2f89d20fc250cc4f507e1284e0c58438941728f45214a018042295c7c648d786b2047492a43818dbe235a17fca5305fe2a7a08ec11d070102961f3840d014927de9ab90d705390a963b782a4894b129456689cc894b129425889c493c3036426a49d9816a46fc7c649c395da28042088a12936f1024203926b037a072c4ec48f7807a23da41ec359107925f65f1926a92eb38ac0c48ed8910700dc441496797da14246374875807a21d2499c695031e538a486c3d31fdd164629d85330b2124061d78fb0908f057442348fb85c6243417048f7806a00e46ea48ed8f861352471c6912245235636f86db0c46208a469c93307e123360e286c08a6b14d42eb48b59046103243bc785051921d601b8de4909b21342ca48699f6e37cc7da8fbb11da39c227fc64f09fd219645a885f96661d7242ecbb315bd2136010808880d32e34034481d861221d200cc46f00311d8e237885e8e1f0084387453d8ec214f20c2c6f703091d2e37b874a8e874aac42e465f86121d0a1b3c5430cbd0b062378762848b0d9c160417f848a05fa3cdc1df21e10e361c6800e8efb036c466476590ee1d8601080168ebf00b447d474b89522ff2176c35905d91d0e25489008d875134a1c4667861625d2326ca8915610b0e16183288c6729aca4141618042005c0b045dd87d60f442a5c4e307e10c66170831905c50bce17994650e8514e62a58538840b25f410282ee8b73312c77c4583849e35ba2a5c9e1060a0c2c59d453994da29fc18489b68a6f177425a44c98992114447f44ffa8ca213224dd023205e0e9c6c444419116125a1cbc8f70e9501be2bd857d096a053424d843700dd0e0609081d486cf1af4126824917250b0635e8c7304962e6215fcc152416444a122c6bd048a0924606417f82fe1af211dc2790ec908e6a34877c8393053424b41618efa16e204ac07f0e12053408f849a804305849428021012a2d148cc8b49039208a45f341c9812a2d248cc821d168a4a144c38a7505ee08ec1b38839057d0256a219285012a261c1d081c9047250fa12bd4ff048f15f4a0483988473104411c83091585072688e8a4f14b615f40e48aef01fe02fc46986d128ca0bd49e0858b0a96153a04aca75250a095c1608095048e2ad204ad28514ea095c1608a3f012a2f741238add043e28c44b2882f15361e54a1591050f122a9c1559260812b2f7453d84b50c8a40b412383ab043e0252160d3470271095e53a9285171644748e591b507720bdc27f8257156a2ae455d8a291566176c33492190a6d095e0109285239627dc2c5911d0afa296c527839704ae50240e4820501fe153c05f82c084af44741cb8021250a472c4fb858b14ea0bdc2be8a5b149e2e2c12b8aef01fe22ec0a480bf07ba153c42c80272966110415e84970c46118c093425797ba01c41c08257047513fe25a88a71b0e03fc1d883d72041105e8bf937923b90e864e48adb06122ad20e4c1c92812229a1c0c87511622ad21bdc64d0a150d9e5ed8ab886cb0f5c1ed847485ef0bdc4e442f9866a199a17bc9c1139e4f8c4cf42bf952e095ea408aa0848f10445578ac527c628aa11dcab515b62a6c10f88788473270c20889c8846706cc77c8d3f04963b9a10fcaa3156906ce0d9824704a2093c6aa417f98e6090c608412395e23ee2010c16100420d6409185e5016a05fc10f81f501fe28bc46a421f82fe2bbc53a8123016a00841208239043e160ca31421f804205fc57781230dbe0bd20bfc1230bd2090494394912936008436f823b06b2087c01f80f901ee1d0c50c82f70bfa471c1b384e302fd087e0918241004221cc1c041238042090410f83a101fe2bbc05c80bf166e29d4a7e8539024611f412b91b7233208cc9878027057e0bca12bc021043e09041d08aef01fe2cdc53a8123047253f405c8257278244741bf837b28764caa12bc241043e03fc59b802107422bbc53a81070247090429c94fd169a0d642af85ff2322299c3278bb90e8a048c17b943b0d0108e612091650ac646245338a710247048ca27421f843e07245a28061043a09044fa807100422d2411c881d0c0229ac51f86eb14ea299c92483f1099608541bd8a4504ae1d843af87ff0f36144c1b28ab48473087c2bf82412321087e0108241292208e423e821f007e282a10fc23908fa087c01042919fa2312c780423980420904a4894fd0abe193c9438239007e213211cc02104825244a7e864f043f21cc17a40b394f2270204acab51392219456440218482008427f86c3016a2d34a7e82f9254a2d143828095082e2ee41ef8239232218cc2bd80b306aa238c35284df10d21a02059ca97150a087c14880b285f3008494282f88d874a1412084ff00420be452481f51ac62b3c55e42f98482270454b8ab9156a2924458429187463d8a010c02102c3174c0b0402184820d74361802125422d1424e82f90522511c5488a23150207744b342f9848200840fa82f9168a08e45678abd048203fc8a09452957b27d49bc89d28043090436182f9157e299455e8021233242e456a911d096a53f42bf8a67232253ec9e3856308fa4f4424d83e7282e0f42010c29106ba09040104abd94ca090417c8fb9096a11e41d08ef918963ec4223846108be) (ReplayFast.packedGroup 6 0x2bae01c8666886f008c21b81c895cb02d45b49136900b20144ad4ad5816a44dc1ad850a900b4df456f41e983d22012562cfe71fee12e47f64abf92aa255c266895c93db2a4c5118a8305f22a324d2d31713492326a1e89ec918b3fbc6dd80ed1c5521de56a8abe8bdb081c2f6437995f60de23bcc4b315891d863808ae4877b11bc43b43218ec20c82104c20907791aae10387788a83005c01088c480df150403745018dda2baa264c677099107061ab81c0832314040c846798d5619e22d1c6d30b451ade23586b68bdb17b44644aff8dea5412088c20902210c9e15d832695a32b7456884d114612bee1848afe95f32a4c4ae829b15c12bde0c9946c95e32bb40c7818d1ba12bb674590170316381256ac0f501e63472144c0b5051244da48dc1e512352b3e1149408959b1a643c286c092d716a4195492f8c9e212a200c401084210269e7892f12d60cc449d439fa19610242f7839e95933f841d58d748f2f109c3cb4ac5958a11341184ac58926125436893f0957f35c40778dfc95133f0c1d68d6494e70054a014a3d802a0b12505c0dd0819274e4f48ece90e3009c06e88708c5718ac107489f8e0246c21d9c89f178d0e964e983b30749274e6b383ad1f9926de32c84b11415227e8d5889e936b534406f80e307350a1e16091db050d227e44f94ff0a624f4a306c60d1c3526ae0de851c9327314c4db46a98d421aa444c491d858210f4143c699050d22b6018803b1a45227e8d594ff0582530c14348638d321b02428ca1d09a626aa41ec4d31339037606e886280cb019420641938da6064a0b2c6d102c91a0636886d90dbe0dea0bec17d10a1137e93989930a9d126e0768fac892300ec5db43cd97d22a1204fc09f11590bfe00a937a84f709ec5398d4284f70e8c1d88d4484730bfc9c64107a1fa383a033c239020e09ec2c4806722be157c01080170b9a1d944c382b714d908e6033810722be00848f385d3047245c44ad894f123e257449684b10bbe4e64473423984f6162408387650ba6019c8f3826122be17f43828021091e0f9411c85d9013214740dd81bf113e184430d888b11ea11d41a581290922126c58280b30c9a2c1c349865f157509ee13d8067020e457c2af85fd106e0d643828021002e174c2e68a89107a193c30d82b30d020bd426f83cc84f7041c03387050bfa2ee40108b7f04f50c1e183891c83cf079c4b24935816a274a446c8532249187e31d9124820f019c51784e907ce02748f38021091e0984033870509d214740dd861f111a041c41b488d80ce1c14274851d037a24a4259861f0042180486d8b19047a274a381cc4b1a7d187e8af80668b07267c17d8a2486cb4ec482786932095087e7e58fc90d1e3f1a0b8c61f1491048e03a89a680cf05c410f8067096a50244c34067843e048c2c4933d02e229940108a7b130e0d942fe837f00ce346a1b2ca3d130d087e10f8123250606f41308b1105a61c1c1aa85fd004214f43e883d92196034211cc48f019e1f1c1ce421f847212d40918261267a2c4438382c7043e180211cc12304c22c44169870702e2299416382d504ea26d210fc021002e08e2091c171024612d4a04883724f22c443839133067606ec1b285650366087a1b2c4b529fa008400b8934846703bc6e6421f8042160a0b8c36502e245c4532802111ce12d4a04942712b6247c4ab8abf12961bd44a493ed04f21c0c06885ad111905c653288e706ca0f942e98233004212d42c182610a7a10d431b847505a604fc5888491043e26f40b84233848245ec1194abf80424934068436586ca00848b8895b123e255c1f884cb1442190432189532812252a4f1d2d113c64c3a1b2cac50da629944738abf04c2008406884b50092008400b87c70d3a123c0a6802710aa13dc09f8b7711b20f9c1678364958b008486d80d0957f00848a082330b052af61d88d62956300dc5db42478b3e2eda033d409002e091c1cf87c70022019c27f4aa392422a7e20f839681530bc4177864f039616ac0544a898042005c41b85cd14d929fe0e580a894f7253c4ad8309123d29e630d861105bd1d7e087875e94eb112c22482e2924b076c492491b83d2077c48d49298e0a4e4a220c8070a9e216422046678aae2e748804307860e0c14333430792460c1c4944a5b8ac6299a524c2dd25ba0b8a51ed40908fa0dfc17a857d29c127e62f487429137155c44d821080cf0e7c3228067175927ae2ce8c94935b52ec32245c18b82084232cc659135a27e419889ea941728f450545918246292452d859109d621ba538c04d290d296e0918705004229242af8a6722be17243198b7f037a27dc6b14a498b2a048c3828a490ac618042f285929493165409187050c0202d43614371a2de296c1b849bd8bce00843e39236928b0e7ca689352914346b48e9489d913a29744508a1f14c629548f9879a8247048c2ca48578f5645b2091c1230aca29940108b7f1ade361c53388570b05048e53280210246160e52e8549883e24f21b8cfb906e239f2091c1230b06048c12a8a488603272420f891e8367152411981b31a710bfe17f89cd060226f249fc7450a9d247648e8945061224fa536c64f05e129ae19d836f2579296e0af815d1a4d295e018803b1a51294e2718978949f078c911490582822412524cd6f04a63c02521c4d11319160e2c18d4a947f)) (q (ReplayFast.packedGroup 6 0x1b4c36d8785080618d459c41758ad60a1ca438743051a05d458781cb1946199416082d3024e0c9c21e8764864f1d0c2b58287161e05d4a438ca30b121992160c56b050e16b43a1817519460fdc332416d8ad611bc8bd8049058205b45c085ad013619d419f83270226123c1f285ed08210c9e115822d064e153a160c04922f615ac237840326760b04010848f07ca1044115822d10aa009c3b28137057a12145c086c1039610f409344118f621d0c146833d0b5d0b062b5917b0a6a478c12d82c0880717a4a36416d98c60f948bd856b08de05b43c2863503260d24247825b273505b6024933b0d82218c24781bd069205b218cc21d2499058e4cf8163063228c2182c84d0b21058e51a8305125a058c5118403052e1042201c48b145a32dc2084305891628b42018021146628d4379841314561fbc1c583fb061248ec5144163a2be28a40b183091469058e2458a2d094e058c496814724b21cd43ee89b524d628d494f8a2a82c7457c51481e3091628b40108a3302c6287c182829f149e1e641458147094e51fa0b1d15f1452078c2458a2d028e100c5cd8229043a28942c184a70c8e46a43c187e30e724e5c0b18a2b00e2475a245c4b3091624a4519448b884218f449644038da60c642018a311456179c519842127b224b2201c4150826100a208d15f14510c66555841f0631100e5198319804224b217bc84d01fd0a96426810285332dc48fa4171893e16a40b84095812a0a6496542918ab618aa13ec55b0aba409a0bcc021156e025601087ec80ff00844e18b2905f609f401089c305f627cc589407d8822196a02dc84d00fa01fc0108b7513e20a4402d80230172025443883c90fb20faa04ad379109a01fc01089f100b602e401188ed052202540bc8a65126905e69bc805b01724bd44399349109a01fc01089f1004623b41488951012a097412f84b528120a942af891910b2505c2248179090200845ba8951121e21bc8be8a48854b12d4a04849d01a602e408081ed10e6090401083f107d6286426593d1014e18fc9b7898705ee1b7c5918a211165016e148802113e2254404a884d00fa01fc013805b096a053440382a501b203dc2ee42a5812a00844f8884d00fe01f4013829100b612d40a6880716ee254412f82a526f2177407886cd01f21b4436c86e3270a18e40ea86a3144d0a96426825f012a008414889f100fe01f4013805b04ba12d4a04814d100e184c15280f9015615845ba824108060754351831888071b2c64f8312854b2ddc25a802126924bd42a583f107d6286426a845d08061c2c4c382a511b2122c28582b922c10a46010800f0ac60364309405b95f600844f8884d00fe01f40138b7504ba097c12082912692183402d80d70d5a154202dc02112a213fc0a580e704e221d44c386c909aa278446d805a89ff039c010895104e221d44f885310afa13fc364805b81ce016a306cb53004227c44a8855f29de2664487886f09fe15ec5cd83950d4a261c94088aa85232bec5a9802113e2213403f807d004e025412e825f01ee03e4351811d0522243c16d429191ae008458185610b1a184c2be8c390c1a0a444eb85fb27b92c0e5a98b0295f702545324a4d88ba0fc249ac02113862c8c59483091871201e01094ef12322ddc403491993e225442af94ef10b22c72306d4211391016e1488b2100b6327c306405b9e6e016c7754875a08e3c648108e0f1f12155462a4551848209dc5cd83bd016a15447e88f571e023f6c43a8bb09157411480a8fb91c1e063c57d4577a042327c78c42a5926a103202dc57700b60a9236fcfb1193e3be204ac095004227bc4a8800f2616034c4f7802123c221bc469409581722134010809513e21c2204ac4e923c207d442680f7012a457c12f851d0d9e1b5c4558115023a0b6c060834a812b07d4426825d040e2cc448c80f7004601f459a835b17361ab436f86d3012a29349d14b35923200844a892f6923321341038b31123207d48ad802324c924664f7800f12312cc603f87c30e12026c9854b2d81121642593c0b510c60a72430c4dd0866218428d86d928192c9612d825f00cd2c867c88c9f1de52a8627d81aa80cb2f1c032823e90f3253c4a5895b10f2247a520c1c5156522960968aa081f7290407d80d711492c6e27d86be94771b4451d46f98dea1be256bc41d27150fbe22e846107dd25d658d8ad712e92c6e7528e190316416a37cc6f915bd22ce55a941315b11d6645982990a810a9666c8279054a1d6258bc3e307c21afa343c0c10d0d25aea5f91e312d51b5636a83ea881f11dc2078474961f008c15c92c4961b4f6c55b44c3898607aa24cc49d0932129257dcafb1451061e34981871ff12c2e7fa86911fed2c2696f8aba960f00847764b058532288c1988a82835313ec0d44ad1874632824b3cc7312ce322a513ca2715a12c0e08e82e093b300844ec4afba6ee28ca33ec67d228d2b765fa90ea89f30f7427c90ca92d7127c4b54aa5955e28ac1988aa495a3047416d4a378aa62e424efc9df1f89234646882de8cf749f453782730cf613024f9c41316151b162a986c492e3062c26d41eb946e2b420f4c1eb03d107860f589f303c225c2559c1cb024e037241ec83d132924960ec892493e707ac0f489f2936725bc4b884cd12ed246e48d89b2954f28c456e8335154d2a2e55982971515) (ReplayFast.packedGroup 6 0x87e0bb813f0432118416684b5220a033c0e7806682ef04fc0238176843304fc0678047010604fc26a8219064a011c10f89290a3e176417f801716ea2b3489b82450b19087e09f84d5064a2c9410f813f05a60b6426a8219019e0bfc00b80470b922bdc438856e8b930c9410f813f246e02741f3456f827e0c94067851ba2fe0dfa10fc13f05b20b3426a8219064a48dc228821e89ab44542c8421f802e44fc250825b043e25fa250c8d50f8d0c9602382d905a60b3409f9237012e02741f191650ade0f8422a8b170bb243e4250832509aa184c4bf44d58ade162423e94b30d6e0582192c66d0bb20c9406782ff002e147c49485190a2e06ec36886d3092e0a3c4389137073622244db8a888943096c8b2421fa66e019a0c3c21f030e2c2a0a7c14f05dd09162be94608017172427480ab09aa002c1698244839b1b2c0bf8c9e8017172400581cd0dc60d6c1aa851b08a211745a984970941146e2e480ab09aa0684968851b18de31d462b826707ca322228dc51b1915172605584d50b9209161898245193e1b2a2e4c5c925a202ac26a81a10a361af436e83570dae0d6c16986bb0c1a31cc6568c9b18b6323c349827906222ba2306d2d10d7a0d5c1ac860d191631bc62b8c7505ce0c443498afc8c1b4b4435e835906aa18341738bdf04f231b462e869312051836648873b18b117269688c67190a0b4c654873b19650916120884d048913560e681bf08c21b5c2e48b530dc6115426a400b8dce1b5c00585ed0c0b06bc30045ed8d7a0874426846100cd002e37386d70c02146c36e86e30156002c1f181a10896188c29e451b88c62d4c0e686d7037e1b8c22b8469092e146c504436586ca406c80b868f2031159e01d8820864f159c19386a88bd7157c2a345dda61e244c0d145cb936a49aa2e0c5590c5d16be58289e48b530f4c7a245a183b207744e0446d8866137493e41af925206ba220c3df164906be2368441001617fc2fe855f0042005c29e85cd1116168434081af0925168622085fd08da16244d68c070b070084068446d8abe110400585fd0bfe008400b85890b56153c445861107aa0f6423645518d02124a220c02116590ebe2ff855f0e8a164a1d4c3a9076a35a2005c35b0d7a08741aa85510a622d4c010858308820ebc00586ca8b070d6c35e821d06aa14c41d48c7c8aa317fc0df85c916a6073429e947d141111061da8b92835f15f44d689a3088102060d78080870329fc1c082f487f7096c8c743ef8afa09662b0858c835f181c087872f103651bc098862d0dda05641fd415f8b2a299c03340a982be35ec2d0815f1af602a423083b52011057e054805b0082057c8028563001e17ac8fe8017008229cc505415f8152016c02083a3035d02a605482e081f7155c0e9810a817b097442640a9815202f48b29004817b03ec80380bd074e35ea07dc0bd015203ec8b280670aca52b207dc0a9112a42e205ec84d015303ec01080bd1c0602a47fe93371af603bc12d8fad08fa09d41788707124103ee7d680a9017a3ff405a933704b635ec7af8551173603ec16f839504b22c1c7c1815f10ce0fbc80440fb9af602f47fe8c97022e056458389bb03e60cec13c80fb1f05154605e8e03266e35ec07680a91712403205ec0bd0937096c8a040bd8936045c7af80bd1ffa3eb405a8b9b0aa205642ee4551960e26ec535858289373d7c05e8021228208647d680b5173609647c192f70a76163205ec0a9201a02f499b8d7b1f5a0e3e2fd8b94817b02a41c782df093617640679141164a0f847d694b304ea449438380bc893717741c782df009202ec1a180a91ffa3eb423e80f505e624821c7c13f05a62c44169923902c60124336832505fe0e3c5938fac871f02a480682d31ffe2c941f08b1720161a542a88331157509667ff8ffd1f5a0e5462040a9815217720d7d1fd200d02a60548e0307620f8c80240a99f5a126c0d780a90b523e0c2dd8ffd0b5e3ffc1af85c101da35ec12c8f5f02ea09e489b915d071e49e45638a6513d917064a7838f24f22b1c9a845af893617047fe449ba66e438a0d7cffd292e29c46bd8e8902b226bc12a8fac815316a4055856b0406126c0d78043292e096405441af9f5a06bc0108ffd1af603b44a7835f1ffe16bc08b41af893600847fe8fad162206bc08b8a690b5e35ea24dc0211ffa126c7d68b110b83045c2ee85af81da4b3a24dc0210b523e0c7fe88371242126c6bd82591f5a3d7c13c8175079b0f3445b45a99ffa16a42d7808d0b823eb401085f70482172c2eed3371af5172e7fe802b01da02bc38f876d05520d7c7ff92cf022d17062b591e30b82045c1a486b502c6062c80545c18ad6478c27a8fff0ad6478c7fe85a90b5a02ac101900b031e058c8598347125e261a2d7d2651ffa16a412d81748b53521c538801305be4b1419d86328b430ec4802458384f23e0a1c6c00b071915462dd86950d7e2ab2298ca010539141e2d6886e89ff108c52e44d5892e2822253c093219e482c8ff448b8b42020a044c02114ce022403344858aae1702051d30f0146069221ec25717c11046960920b0c090df61be81628647292416e82b906461dd2201c1ab12ea058a193c6ff0ac21a842e585fd0a0e24fa160c05b0086097ca5c4287a49a53ca0bac17513321ec20bac175042e014402180670b2905d62b5846f02ea))) (q (q (ReplayFast.packedGroup 6 0xd6c06b809b07c603e41348aef07ba102c142858f09290a1610385ad09aa142c1ad828529fe1d7425a8a75128109a6130855f299103e642680f90e121a8c1f2811f08e90066285801904d2491c03e40198a16141c2ea82f7040e03fc38492c510e64d2406b85ad09aa00642d286cc803319d41ad85f3050e1d7416180188a1b016c07f450b80b613e693380fe89af2bc45768e1103123a5a26ac859096912864658207258e0c9a24ac0d7077911068f784590a3d10261c9841d072d0fee2ea867106f50fdea0893e487d3125c24a8585073901f603e938907d101f6010807c87d3008456c43d98bde473a1c6c4f70bc10a1e926858724d508ee1708bbb25c103262b283fa80870f640218d370ac603242c6857d07ed075e120884c8193010c69b80c907623ae208bc5550e5903260218d371d060e346f180ed0056075c77185f70192393412888e529561d443a687250ede0a9c13b889118aa02bc2cc8e6f011a09c2064c0431a6e3a0c1c68de301da00ac0eb8ee3081215f423e80c91dc20f4c22684591d9e539c1f981510c89032620480431a6e0e346f181d709960fb406491531cde4594433825b050d03260218d371d06075c7718409071a378c07685f712660fa475584cb07da1c743e9823b0192144476e84471dae2f0c08b40c98812075c1c684cb07da010c69b8e831dc6378c07685f712660fa411d87271032171438f876d054e0aa43e487190e461fc41dc838b0056008421284d707e64c741da917f0c8a1f1476e805509661e7c03d80c9132908ee0eb8ee30bee3a0c39388190b8a1c7c3e480431a6e0e346f180ed096e133421283f329fe120472f823b1cdd10260218d3707ef0eac76243e984aa43321c6c0431a6e0fa41f0838d088e0ed476e438d83ae52cc7708e83008634dc07a838d1d9e008476b84c1097225521f4c3e91c9a15940248b2504350fa60218d371d0609440eb88e5005e08443a688131dc617dc1c691131d9d0e361c683d71d71075e74181d7008634dc12a8e9a83af075c6f183e307b30e3475c41d7815600840eb8e8301e624f21c6c3b11a6e010e1ec8e4d04be0e3475c8043292a0fa21ecce8307b20e3475c8a4507d30e8c76243d984ba0e3475c8e831cbe292c085438d80b6003c1c683f30482097c12e8e4d1d06493472f83e91dc623941ec820e87d30f8c1ea89d31bc50f663a688131d0639342ab85fb000e444c73788671d9d0e7e4ed829712550e6e20f895c863b06ac1be417183ae0f940b841d7835e05c422e801182e211040d783df07b2075c008805304ba0e6ca04831d06aa1b2c3dc917f130e2b421cdc4e909690c760b884410bfe0c7429e41d78a7a05c41ec85fd0bfe008400b81d721961ee40e281cb0f7603720ebc17109d2160a0b8c17103ae008400b80230036004c2fe88710b05075e01081af0b9a05c425a81d70d3a03420d2c1c5037a06920ebc021002e16242af854f0c6e16240b8855f0bfe008400b854f0bfa06bc0eb8461088e0e241ea80d10f72432c30d8a4083af008400b854f096a10d4482847482e3174c1cd853d02e2162419781af0bfe14740df81bd23de489c24e855f0bfa008400b81d70696432c286863f073e0fdc1f4800f10ed0fde4ad891f0c16253a1cdc1af0bfe14740df839a82e317fc28e81bf02e206bc1cdc5fd0a7a186c53c8461164a2b9a0b8c58902e2075e0d784b30bfe14740df81bd037247bc913855f0bfa008400b85ab0a9e44bc30d85d3069623d44338481128a49aa0b8c32f02e218fc2af8021002e0e6c2e6864f03ad0e7e1f1808b0fa1075e2fe85ff0a3a06f486581d723de06bc24e8987082a2b0c89d8aae873717fc28e86d90372131c0eb91ef244e06bc24e855f0ba60cbc31f8021002e1734327892122e644ec498897709a225ba0b8c5ff0a3a06fc8f792270b12157c2fe8021002e169c286850b0a9e214c0b8834b0bfe14740df85fd14f105c62af8021002e16242ff851d037e169c2a78021002e17fc28e81bf0bfa142c429855f0b1214348f792270696150c2af85ff0a3a06ec0108017125e06bc2308b25037e17f428585890c2205c2192c1ab02c5022e230845d0016011c09f808b246e033c04b809d07ce0c944de85cd0ba20e7c1fb84b30e0a0e6c87c851d0376019c3ad82c9040a08da1fbc13f08c2117491b809d07ce0c944de80470016025c067808b21f2118403383f70a7a14dc11b43f79142019a1cfc13f08c2117491b809d07ce0c942e885cd0ba626f402382ff012e033c045866d01a20cbc00b84b323de1c141cd90f90a3a06ec8d69463164e22dc059864d07ee24bc552840925de447a192c13f08c2117491b809d07ce011c045866d08c6112c00b832527f212841cf84d523de2a9420989e489ab04fc91b846308c2117404e83e7073e0c9400b844b0942011c336808b27f2086425a832f087a2dd4524439f802e112c231813f246e002c230845d013a0f9c19284a1012e033c1cf897e8943175404b84f9059212821cfc3e709660e7c87c839b121e1d6a192c13f08c2117491b809d0bd60f9a122c14d128108fe8f784b4846f46b411b8589047d087e2698a42843304fc91b809d019e0864230809705a605dc10f84b322ba0e7c1cd8529164a096c9cd913728c5087e09f92370432112c22e8461059a0b6410f801712fe0274250856b07cd) (ReplayFast.packedGroup 6 0x1c4a0e3c0f71c7a094473940f780c23a7407b81a31d5239cc27c8d2b01ea071c6e983e10399071e0308e9d09f234ac73980f503463aa407b81c707a6073675381cd08be142a0e6c043296a1a3c4ae41c780c23a7427c8d2b005602ac73980f503463aa475083ed0a2a11940214061876234ac0e3806101ee29a49a0848a838f071c1d18e9e838f0ec46958e531ce63a2c12481c71c7a042c3a48755039a03dc0d18ea9114e15f4a0481d104f2398c9f984bf26aa219c07d8ea083a34fcc2be8e8b097e39cc07b83cc839b394c13b924d18d64de474f41c787624cdc69541a99cc6219c75040f79ce603dc01080b500b6143469583d7075614fc74f83f703ea105a0d1c1a9034503de07b8e9c83530f7c0058e7303460f8c6e981c71a5603b40d48569093e03fc06883f307aa3a841ec80930fd21c743d783c1077e16645ff854f0c32187429081a0838f0f8c6e98e7307aa27d400784f91d4209041f989e91c7906a60d183e30a1a068c1ea81a91a564cbc075800e8353068c1ea83b507563a940d48e9e837f0fcc4f441a98966266414241a383463a7473983b1074634ac0b88a451d3d068e74e83b1074634ac74f88c7058209042e48e3c834350044ac40f78762016c695409f8016027a06cc5e7050a301a04ac04904061f0c0d082c7012a07140e5812707c206f406a84470a31035606c807c812b036404a915f00f9025606a80f701b2146c0e582c72282096c177820300921f0c0d081c5024e0cbc06a80f701b2035c95d9463160e068c0bc809526d1068ea318b07093a00843a385fb156e2a740f1896515bd0686101804902761f0a0c4d2970a5626a20bfc3791192280a089c375222d00460898b3d1349002e00581d1037e05fc00881010dce148c03e417f80161b5c0df8c08802305fc00886bd043a098400586e703a2141448b4011801613e40bf80110dce074436b81bf06b60d5408185fc82ff004435e821d06b60d54298400b8016181402d870c8017002c0e686cb0d7a0d5c1ac835b18ea315c6298c7f23d24b44137826d19122f2c2a18023058a31bc0bf82e718e505fe1ab835906aa2a5454b83310666129a005c00b00232d5c639400b8862002c0d081cd0d7a08741ab81bf038e0d6c1aa82230156068c0b1818904f214c45418a85066232d497a8011226d002e0d081cd0d960d5c1aa800b05ae05fc0d48c75181a2f2c64485ed0aba0eec62a80910ea21c948ff8181084227920d4c00b0d7a0d5c0df81c706b60d5413c8a83150a0c44198833302c606a4549431180160d6c1aa8cb525ea17b489b42d7839a0b5c005860c85af0b3435e835706b231d463783110b5e31ca0d0c1cd0626002c0d082d9059a183463a8c8b04ce31ba0d0c1cd0626002c36586bd06ae0d6c0bf85f304f22a0c16b81a117a20c445e642d786ae0d6c35e827915060d545428555006e0b5c2f78c13066610422f9c6cb181a0b5c5e54313839a1b2c0df81c70626088c05581a302c617bc0c4c18917d917be35e835706b60d5413c8b65150a2a0c86483310e92042c6094313839a0c4c5f68c7518e617bc63792e303420b3c6408c05191517be63a86bd06ae0d6418885af85ce2a52189c1cd0c1a1af413c835706b20d6c1aa85f300422a14583888f012a16bc64d41cd839a0c4c2f7860a8c1b4bd42f9460b844602ac97a86058d7a087437386d706b60d5429885fd822a44da2f9c6bd043a0d6c1aa8531164a44da2f7c31308631af410e86dd0dae1b8c1ad83550a624cdc592870d15a90c4e0e68bed06261b2c1ab835525c60b2c6408c8b021e156487b87a91036159ca3781810d060d2a189c6cb0626312c60643138d960b544b341cd8016073497a86cb07620e8c5c9843118f90b5e2ae80370422215c3a841cd85a617cc2f686cb0bde0b5c16481cd062630cc6078883185d17b60b885ed035d17ce1ac835500164bd41ad895f0592073435e8c0f05ce30422f7c00b25ea0b2435e86e70dae0d641ad8355039a303c6158c1105ce257c22e86048107016c04145e187c606aa2e4cc9f1d3916b60778dfe8b4f21640e44537831637020dbc03b06e61824086853722da0ffc2b3868b0d0a1e8c3d481d90306041440d935926c24ac40a291ed0c861e343c7878b0f0206dc40782eb011e166c11045a59b320f4c6c945a381de03d470044398872205a2c2c10f15b915be3488553110114f629b852d146d06260c48c748a6f154c31791a522d914562a982bf8bf60afa285c3b51d49141e1268e4e89f3097c4fa44d5800a4402000c001110d10de00a84368977192c96b44a1940227da24ac70521b507a6259886083c3078428781e888ff077c4924019804200621fcc047018a066c00588b8878b016c23f40a5838a0292194c05b07f102de0f680b683231bbc0c842c3860625ea142c57d135909a61e2853e80f312ec03c854c840f12cc31e41db8a9e0f2c0b0411f8bf60be208ac1710c01027e04f8270822707640ed81dd124503e6963890f09de1c0496385a329de15fc3a286750f624b1c8f486750e8a53ba00cc05b01f213e42d680190b220ca408181b9022a478c089822d0d562c043da411581f21edc8f140f98b5a1754437401981f200640fa850b01ae0d6c250820723c615a49c8914d054a2cc428a811f022a11d207cd1e10033141c2ea850b0a0e128400c816d040e)) (q (ReplayFast.packedGroup 6 0x2a6424a8a9a829b006c010808b029905b63828430829b006c08dc46102e22932078c39f0612267414b8af481330f2c2734047942a287442884cd09be283a00dc01b04b6097401380471a36009c01082410d8615dc05a81a914f5011e0b8825d0036009c49489fb009e0874010847d1a36247c4ad89571072252c117816d0792512a013c92914c9006e078801b0042033a00dc021002e241404b809b046e006c04d858b02e202740788589004e52cc0b040278136026412d858b0b12008400b863728aa0adc25d82dd03760cb433792830695006e04d858b02e2008400b809d0132006c12d858908ae009c2a186210c3a081422881bb0c3e0b74941819e804f1324669401b81e2162c0a681bb037a006c013809b046e494c4de8256804f011c0108017004e046c1f481c906321e9200dc04702e2008400b801b00da11f4331414d81e2011c2c480210cda011c01080170776053404b809b06ae054c11b414d87760534104802703aa441408d835501c60fa2078c19b032e0eec0108017017629f2044c0210ac2116c2248463011205c40cc834921f2497c8f38c1712c612d403180f0833300841a4803f802e00fc87c8199033a0c4c21d8026869302240b8845b08be0fc2044c45f0ac202221a0c559221d0c6642c83c707d10bce13b848d0f0906de9238768805300a40db41c7805214020c9c029255d04de31d84fb027e04dc1a482e2826f540c09f81370692178209bc349027e064c09b88d124220d0493381aa8327540c2b5813f06320d240b28c170b9e212a0b6c20905e504f60b8888c826f13ec1a49503026e05b49dd4137863213ec1a4819302ca48c40e3801705c60b744278137027a468414686c10d7608b411583230dfe2dca1a3c6ff0bd204520d0c1a1083e108456c43218ba615f4a774319827e0c641a48aa0863304fc1a482e322f62c6a0f7c3f905c5071e06083490a8906163ac848c81ab0354080407da39601f20b9c4b5165903a648f84af03ca06140e387fd293a132c0b9895d068e058c26789550ce603a20b9d49d09961e6c266816312aa05cc43d41c78dea12bc0e341858dea12bc0c281c7905a17d20c2c94f030a25743cc912b06321bfc2e98274830b0c0c25793e302c604fc0e38955099a44b48ce832f0ffa1e044168184838f0c0c25793e302c605cc27281ef098a4ce40e3842712a620c48ce41ef895e079433f894d066625920e3c4af27c6058c2728173098a4ce421389530e96153434987a10fc906464a5891f016a143c0c8894f06320eb408a81630dfe25740e384cd12aa0c8406841c7860612bc896919d08360cbc3fe894d215e1e040e341918c86247c18184af03ca0d4405a850f24f225740f786cf0e0e25644bf85f914a606444aa41ef923e12bc89981ef02c6134c48d43ad860612bc05a894f27c625741d683198a1e44dc4bf83191071142e52e8ad9053e2ad2283c5530085129e4ae8075139d04d60ac8134890722541d941e983d21b443678310888709441084431816a04521d6c6ff02290d6e05b935a86b33ee41d68fb2864f358c1d58fb284631acc24f8326803f18ec00f41ff816a1b0489b40a1845a088a00fc1ff09de47841c380170e0216345ba857d003e26ac45a401f870e16342be857f0e020d643398b75003e13bc8f084f32852028417f83e307ae250c04b8231047a110c4778113924210841c940a1870e16342be857f0ae21c041ac86730cea4f7c00f91e128521a0c21883d514de16cc01180a106b608f408944318e020e1c2c6801f09de50a48f0848301f2145c28e8461037a10c42239137130e21a2241c4ef07d9044e4c38112803f1c04277851d03760e1c24191e1002e007c2e7892f0b29007e4f3801f0afe0bd2241d1e1002e13bc38085d313ce007c28e857f25b510ce69a85371a3d07fe380880b170d044e7df8fbd1efa3ecc7d085530c1207fc2cf8112886317c4360412d9572270455b812d152d0e7600b82ff019e21c41ce43fb8bce25e2005c00b07f508de0058236864f002c19343af80160eba20bc00b0aa10f660058910879b002c432411d8016047205bc00b016d0f06005885e86f7002c1bd43bf801619e21dec00b121d0eee00588bc86f3002c2414375801616021adc00b11450d66005889886af002c44b4355801621b2198c00b0e890c4e00586e483ab002c0ea4311a4ba10cca4542d78c62107c990426d80ea3bd44e54249a61e1efa121c1cb15e5088ea7a83bc83a3058c4ef89d1161107360e685071a4d073612a82491a4906169b981850556189416f41c785564dca0d4c7070229068e232817107da117c9478021002e16242b186370a9e0f1c06840f78d2214f205ec6b108b606bc2b0854680c33f0c1d18fc08013068c75480f71c7a06a40048ea10b3a02f4695843f1ce500260308e9d07ae00220d4ce531ce603dc71e824300c23a7400481a31d5203dc71e83d70f223a82004c0f71c7a018474e81a31d52374c0048d2b001e27d41f98e73048209742cb94a71ca61d2486487af16ca302c0d4400981ee38f40d18ea9001252ac73940098ea21c940d18ea922a6398c07b8e3d223600242ab8035188a3a84077822518361d34409874f10361c6c3a487d300c23a742b181c7076a01ec75283ab03b23a7c2be918b0c060f4c22f84471d4e010c75186290d1e1b1c21686f30dc2) (q (ReplayFast.packedGroup 6 0x11e02385e708c2008400b805f00960f5c3e384470f4a071455980650212123a032c05f0096011c01083d7180e05c423e85e70b1202ec1ce405f80ca011e22c804700ba008403a805f1ae101d602384590b12008403a83990966034203ac02100be0eac7ee405f88621c14068404782e2162404c81a9010e011c38284b308620e644ea4047848205c4230805f013203c40ce8047088e06a4043811504b611f41eb8021002e132c312888d0b12048c0c09203096a090c86b8075025e50c43948feb1fca1f4c475412389960f5c0b894b30982048a08ac625022906a6023844709960f5c0b894b30982008400b80f10c4a223404c805f092a048c0108017008e111c025846107ae1e940e28ab302e211f405d8109858e0e32043c0f10d1e05c4010801709961894446809900be01d420a8a04808f111c078817100be026407685f7010e011a076c0f50b59011e2fb824102e202640ce802d01e2017c08484cb07da0194a59847d0042005c312888d00ba162c2c480ed008e1c1421880ef1bf1011e8b881590996008400b84b5008e10f40d49335098a49f41e581b90a9e4a0c31189a10cb20b1c0c58e168353269c90184fd14220e5a0cec44702e203c404c805f08c217dc0ce83d701ea39ec7408e790d1e154c2ce84b90b7e205c20f87cc833b026402f846101ea08ca078c46101e2117c02140f180be026422f819d01e216242c584cb0042005c22384e702e2223407a8ac51e0e096c7df8159035210544fe41a98b1605c42c48021002e125493a80d9281213f4023419d87ae168a078c20b088e117c04c805f08c205c412080f1022b03d40d440f188be026402f82410bee03d44f58fe68133017c230805d02e209042fb845f01320f5c223811501e206740218d511b6a155c0e9c1d3269906762fb87671b5e34bc6a4859d15d503c602f845f01320f5c22380f104b6132c0b894b3098201740108d751b7236346da843109721c1c382933101b2502454f40f182e2017402f845f01320f5c22381150d1e008400b84cb111a17dc0438d8511e635b412d802108621c1c382887d01b2102ca0480f1257d045626594b3098200846b98db31b6e10c425c87070e0a4cc42058a8a8133017c02e81710132502c6b9409988be017c230805d0bee045404c84471b7234bc0c584390d8d02662308099021e00cc0c581330e62209460f80f31ae904566908447010e346204cc0f31a4d017e22f817100ba1184223805f0132132c2c585890042005c08a81e1043e06741eb84e683c300842c4858b088e05c400b84cb111a0174230805f03c235cc6db8d35035a043c4858d1e83c305c408a805d088e017c26584610042005c446858b0b121a3c6ba80431b7206b4087890b1a41067626584330d1e34840c58042822b05c401080170996223402e844700be02642c58589022a06b4032887c822b0174223805f099605c40108017111a02646b6887d21b649144c884b9033a35aa04cc0210e0a125400f8431022a35cc22f84b31aea2c6434793f71ad1017e22384cb093a162c0b885890042005c02f825b08be22340f580990e0a47bc28e91e70e2a10c408a85e3296606e40c3880d284a230204cc4cb004208dc23e94b3013229ec1b24099846e132c0108017065e0b1c31182f10a9e026401081e7136607844b2894a846f008400b870706d60b1c48a41ef835621fa0f3c4cb002e20f44ca8939099a263c33b9334833b0f5c032405f888e132c2c581710b12008400b805f08be22340ce90db03ce10c422f8461048207ac34780431c020ce478341eb82e2008400b84cb08be2234010895c83cf117c2658021002e0f5c0d684e703ce07ac347899d127606ac22084b312ee24ac65b898a83d7008456283ab26624dfc7f041e7899600848f381e6833b05c401080170996017c22f888d0712111c2c585890da21c140ce83d7035a139c0d5887f0176079e43e868f158a4cc205dc0bb00ba008400b87a5081607140de883307b1067603287050b05017e223846100ba017c22f84cb0b1605c42c482410042005c44681a9035a06720d4ce811fd600b40d4419d9bde37847188d0f033a38a20d6c4cb0042005c1eb843109ce1c1455f41ab843e26442678996833f00848f3895d12aa1334a17405f88c205c4120802b033e117c02f810f0316242a02fc241035202ac2fb80431c96156c62a934f1cda1d343b782a704ee017a0d4ce811ff20674782419f88c23d0c76a818b0e4202c2076ceff01da37aa084c1090e9a204c0ce819f01da1b1c7f5419f82121d3c40d8e290d1e20fc2968484833b04243a887310e921f4c28190eb09a243ca0cdc1090e9e206c3a887310e921f4c2ad810f0c0e140c21690f30bbe4baa0cbc10f0c0e046e3bb842c80cb111c0b8846100ba162c2c4845f023646ac86d86ff0e0e12542f394b308fa008400b845907da0fec1e3854f0c4612ec0328261058e06ac0b181eb09ae21dc490411b82e252cc23e858b0b12046c205918b0c460aec923411b82e2017e43386d480bb05c423e825d00420174a049323096a258c9978a2e80bb022412f802121f2065c08d896300be01740f7411b832e022412f811b05c506662308a4c832f0084197849d02e2065c0d6927501a1065e0108879032e06640f38415083e2abc24a8ab48333105420f8ac3092a2b6a0cbc415083e) (ReplayFast.packedGroup 6 0x3fc401080171fe604547f7813d0d1e24ac20f8a16822b0f841e9844d1bf63f8c7f4837701261d7a084c0f1000239f40b88ff10bee09047808039021237ec3ef859d1fc604547f9889b121904560b880011fe2090407881091e0237eca5387511cfa11945098fee82133fc478085571cfa17dc1eb81d31fc503c60008b251fa232c478040bb993e3cfc7a3935f1c8d026606c8285001e41ec1d58db0810f008400b887080ef327c7ea405d8926017424b407580ea000400d826080eb01d4000801b0b1605c42c482410042005c0208c3d14123fc47ab8fb91fb601dc29685990b3a167c2a78fe31f0243e4043801d13f2314c18782bb1f4e0b9c11387570559021e020820910b63e9c1c88fe880ef17dc7f88ba11e0101d6000801b0b1605c41208021002e17dc5328ff11e022e842cc859d0b3e3f8c7c080a704c2010446785a700c6216a02ec1c30376072c3d28378808f256c4a580e912ad000603a8047164a01740b880bb275e026403a805d008e2c9405d88ad0002162c2c48021002e17dc0438bb6806314b403b400182e201740238b2500ea02ec9d78075076200c42fb817100ba011c59280750176000433e8d510d8e204440b87d30f56443c87b80051a46112c25a8d4908f230fa018c5f702e201740238b2500ea02ec000816d1a7a3c1478380310d8e44241a04001817601d40238b2500ba00041d88d4c817732c403ac07502e2011c04c8eb71faa05b45928f2f048212d423c80bb089241b408780f10a4a10b43ed8753254d03c6023807502e202ec224906d01323adc5928f2f00ba36941208135204902ee023817100ea3f540b684b5013201746d2800108ea12241d590648133011c02e809880eb011c02e80750133053403340758176162c2c4804702e200041f3918b013201d40b688a908e902ee0b88047164a026433e80750002017412085f701e220643a987710212350c77880f501760a9c13c8ee88177011c5928001048201740b880990cfa17dc07888190ea604247968f310d1e205440d83e70b16162401080170176153c301862e81e344342e28f950d1e3e4a05dc599078e170ca7f88190ea6042413d40998002011c0b883f100ea02ec2248463008e2c942fb824100ba000403a80f10132045471f8f29021e350c796816d00420b2c785860f0236171440888170fa61cc42178121096e03d40d5411b808e2c942c582cb1e1638fc794810f000201746a18f2d02da05c42c48021002e046c3ed87330242134c26894b301ea263431b81da8243011c592805d1a8600b4099411b9e52183c71f810f023504562ab81090e921d343e98813221a17142e18f931f1e3994296810f1012134487440f18002011c592805d0b1616241208021002e17dc224846301e2155c084874d1026170c043c599010d0426108934d005e34b2078cf2d1a8638fc7908f29005a1a540c6810f0b8a312440b40bb8dfe10c204cc0bb00424bec04d8001008e2c9402e82410892026433d85b70e6e3cb46a18e3f1e223ca479381590972271a05dc02125f600040238b250bee1d243a687d31026112404c85990b6e170c29285571e5a38fc7948a391e4d02662c580210b12005c043c6370a9d01d60008047164a01742c58589048217dc7e98efb1ace155c0178075010e3254108859f0e9a3dfc40985c50d2a3f0401092fb1cea3bec2ab8fd3002e17dc3a4874d020a1f4c40980bb0b7e11241658fcf1f4640045e184d1013102ee73a852d0b32153c98786170c2a0c3c7d190010561021e77d85f711363f5a03ac047000205c41f8405f8e9e14b4388400182e2011c592845b0cfa111422e85f700ea000471f8f291e623cbc303810f010e11e421687d51026017c8898f2680bf017c2fb8047164a01d402e80011a8603d4120845d1c7e1114794810f08b63cc4303808708f210b43ed8771054e09dc3ea881302e23cbc33e910d10ce3bc2043c05f08621c1425a400180ea1174023805d000201560179434800301d402f84310e0a05c40238b2508b619f4222845d048217dc10887490e9a1f4c409800120ee010c837810f096a11e45e2842c80030174023845d088a116c02f84310e0a01d41208171164a19f410887490fa602ec3a6876f010e0e2c2fb80011d623adc07a82a90c0e03d410887510e4a1d243e98791256a3abc07884790cbe4ae402a888681e310b4006911b07b63752000c24104221d4439887490fa61d3c04080f50002056480f40bb9a5a36840cb8da680eb090464f8171008e1174592805d0bee01d41d88d231a9e00ec65580bb1a8d01d627b8589010e4e3c02f84310e0a1c1c05a845b088a11740238b2500ba162c010801729e626d4071869d03f201d205dc3b11a9e091c4338d3a810f017c21887050e0e05c40238b2508b6111422e805d0482021c010827b193e02ec16b80f120c2367c7568829005e066a078c2d7075634b46d08039033620a205dd0670756369a043c4310e0a02d423e806480bf011c02e805f28c5019622784b480bf13d42c48171008e017c592805d0b16019425a84f7010d026687485671df5021e010844529664e3c02f85e721b61c1c34e847908b6117424e8241002e07e403a840505c60d2c18780871362327c3bd4087862e0aec0b04075a19607541ed83c700a6153c438812114750196023805d29fe019a02fc49526fd))))) (q (q (q (ReplayFast.packedGroup 6 0x22c45404069809e1c1c0108275027a4642013c02702c62b1c027402780d202f4013806d14a2491c4bf4027809e1c1c01381f723d60f9413a40278302045c0ec804f0e0e033c05a8b7f029a256c4ab80e906161bd44a5884512a65024328913313c6009a0a6ca650e0e0604149815101a1045e027891f22be045a05ec06900da02f41804117883e272205ec069017a01b408b804f029a1c1c0c0814f0526054686d92470b76174c4f6414f96fe11fc426895b12ae03a418586f5129621144a9814f2811045e03480bd00da0534027884d24c60c2c0a8894d12ae059c37a8121162249e4197895d0bb6134c17c866b0d3e1fe49ea80330f120c5452d811716fe35fa0a8c06d24c60c2c039884d0242053e52d8a671afe1594381414d809e127428f8a64817b272c034895922d20c2c426917080d300840348ad900db457c027406980422aa40b389cb009e2b7c25782f70156456457083350d3d014e1b7804f809e0084034850b083a013c42680211f1a4d9c0b180690a1601b40f28305093a280410e8ab714be2b7c37b8053153a1a242ba82c30ffa06348ce4053809e0084034850b0c660c1424e884d1f1a4d9c0b18ab727c62b8456f806d05ee02ac45d8a0113b20a0c1528185046a021c029912d237a14cc2db84cb11fe2b4a043c021037207b4586938713c901b60278021138226bc14f89ca80d3013c4268021229a3e32029c84d05ee22ec9c3930e809f0a749ab80bd04ea1c1409e94b308fa061405a859301a2013c2b2856324d625f4923924d2356038c20585cb00da01a41ed84f7029a43bc21b845100a6021a0a6c15308ba07e402982ed0e820702034d357017a09d4382829d01a2038c8d5924d24d604f42c985630ac20fc4034840e827b0a1c06840bd853a464414380d126ae1c149ab85cd016a42ec14e8b4d14ce0ebc11184a1249a439418f81bd01be034428e80bd07be019ca4b848a82674cdc2b2916502bd048e0e68d2904963942090c24100ce45940d9411b888225fa08ac001240618ca078c22f029d036693b833d07f902ee99b8590815f00648df4099926e266c4b989270bbe262202ec55b0c0e1ae425c881f104e1f4c3a984d5085d013e522829d24d60342013c1bd0d82474a00dc84d0003009c05d80af0002017400d858b02e2008400b804f164a13e4028845508ce11ac494888d0042005c16682d3101a04ec09f874302c602646b78187094d0266a17839b09a60d944628a7a80eb03a44a5404f809e00040b880bb00ba006c2c5824104c2008402090f912520262027c05d000224a403a80b50042005c233846b027a013c22a8171015e02ec00d85f7048204ec09f874302c622dca17839b09a61e6c8528e2b1e8a33f4853909d0ffa1fe43ef94a70d0a189c41687e70b3a166c3a481c710021f4c320842881771c1c21880010a3e1c1c02e807505a60daa057c05d00420864000801b02ee098204cc577078a2a8a02ec00102e2008407880b502da11f4057838900ba0f5c04c405d815e03c41c4817108fa05b405a8001004201741e9809981b2034202ec099000203c4057805d09f2346c21887070dfe05c401081a314f625748249107208d0266078816d14c90176078816d14ca03c4057838908621c1c37f816d016a162c2c4800102e2008400b8241017601742c180991a3629cc2828a0a813302ec04c855702e2000407882410b12162c05a816d08621bfc38380af00ba11f41c4858301b20f4c201832f07e600842fb81151db24d343a8874d0f9e1dbc21282a914f644b208ac0bb0132155c2c58589004203c41208171000202d40b684310dfe02bc383805d0b0652cc52985f703564f846ee80391136068c71740998b161624078824102e2000405a816d08621bfc05780bb0e0e01742c1847d071203641e98e2d1db64294079818b27c2156c0d190a880bb0e2423e85f707ae0364007805d073223e42ab80992226167440c8c950ea64d34698405d801e0f841eb838908fa52cc01080170bee017418884350a9e05842cc809b0cc653cc08d8115174203d46de411ba14a32546dd41158042067c0f740d98042005c06c40bb81e202bc1c4817108fa02d40008021002e02ec1eb811501b3432c06c843701b9045600080af01760f847a281711e8e03c421886ff02da162c2c48021001e21f46a5868f01ea3d2422981ac817703c40b6802101a200047238ded006603c49da81711e8e02bc1c185f707e6539c79f811510861c9c40c86c703463d22057c0f108621bac0b6858b0b1200040b885f704822c9405d854b07d60fc42658a65024202bc9da8ded1e5645b401b8bb70f5a091c2cc87711de60a9c053827704e102be01080170bee23dc64f85571c36331c759811b01e61f7c62a87490ea24f8429685991f22041439287cf0306153c2408225015e0d9c1f9808f200610944dc90e7028a0aba05dcb2501e205c40b6858b0b1200041208a650042005c2fb812101760f6c23b86370a9e16645d081228177048405d81330f2241a2099c0bb1e55048e79584911c8d04867a38c9f20e5046e70d94a71e5504562d48f2a821348b4130405d8042005c02e40278002009a02ec15103920f2402e40f18002009c00081710042042412d89291f7203c416a847d16220b3c1788aa281e3000473e80f1021213e46b7825b1eae3ee41b8892902e2) (ReplayFast.packedGroup 6 0x1ce0008b5b0ac616342bf800300fe25445ba857d00961d0c00b8a0b276e25fc22084e9226e0df2025d3b7002e008c00e813b05be049415c82450096023c072811d02764edc08d913703f213a41be404b880e012c1e9837d08e208fc1444045802e01145398072811f02843a1813b05720b7a03fc0030a19012e935899280070f5c0018005000203aa002c3d70ac64624042400380b2000c00283e3001e158c0258001299501662b185790b26158c00093de8097165401086010e0a2382001c00507c6158c1eb83e10096080c27c800300b201fc05a916504b600041fb84410b1a25445ba857d0af6023c05c8aef229a07d4419809f130e029c5038f6b20721dcc818408f843208f489b82df037a072c06f8111014101fe05a820307ae012c29f90cb043203741c682fe80b30f841f180030d7e00141eb818700b201fc0009189180d01fe001800507c20f8c35f818701ea01662b1808f0042000453b8415128d000e27c8203000a000c1f183d707c20b4c16391650936000407a80590ac60fdc220858d12a215f453689870ca901668b28001058e0cbc27c82030ac60164347807f0bf60fdc2208ab71396254456f81e314da12c44b28a9c80ff53546b88fa91eb200bc73f4059a2ca000402c807f012503d61eb80eb8ac62d6c8e7858c8127158c047c907088216342be87790107020c2098a1b167e2df465b8b6c810728145978b5f196e2d2a03fd16500020b1c27c8563068a007c4f3930d05e216342be840712fe01fc19340598bf602d4570801f023e0682017c02d05ce0564086808e800b09048b2824113ea158c53381b2800700bc02c8003000a09441298fbe800b3c7c12a8f068007020c02c802f0006010c2b18005000216342be83b50756422c8198f3d088e155c09a9084800b013c00291891591020e1f18083209d0216140840681070f8c02c8f4d0006010c017802d02b2020c098810f2146111c075408384a600b43978bd880b3000c021802f005a0f8c1eb83e101063fe4855904f01ea09540ac80930e561c6403d90c300b23dec848825b0109024e098812f021a063405482c720bd020e0018043005e00b400283e307ae045c0648083058e45940548241021a03f41c78fbf1eba056404940fd81ce22ec577809503aa07d407e80b5023f14fc1fb40fd821a3efc7ae82e7218601d603a87168107045c064802f0006001402183e30ac60f8435f808315de03f41ca834d014e3efc7e581590165029e35f85fb15c205e41b240838b1a15f41c78ac8805f00141f183e10ac637140178d750bf6045c6c68dc51b8603246ad80830d7e367434a8ae08107032410182c701520b9c54e895114d900be1f18003000a37141eb8db50b3a010c6a880390cce17ec6ba400587ae020a001c45507ae020c0178db907c637146da83e11b8604fc2308003023e3542001c4b908c236fc2ab80a7000600141e187c10f7a1ebc3a987d71022083c2159113048211ec2fb83b71b59029e2ab92e522021a543a480a71b3900be1eb8083027e115423083e307c2048c017813d076a428485490990aae4b9488086950e924174053c7d3014d04f6855909b0b3a10fc7fb412382460ed48534123823e0ed47a4411f85a6086435f88bb0ada130a075c3b52151029e8d382c90151020e025800f01d6020a049c2e7011f4a4c03ac755020a149c92d40738ac627d4007800101ba184a034c001060900ae0398e8d005607ec034402b80e63a34015804308be01a62b18069298e0992034ce9500e63a3400089f5076a34a2015c0731d1a158c0158dd107c63a64034806d8b1a00042c94069805637440398e8d0ae215fc03a81fd1ca100ae0158d2900da3a640398e8d13ea016c738800101e62e22015c0731d1a01a41ea8069011e38ec73880ef00e63a3474c85fb07a63a5c49990cd1ce217ec077806900e63a341e98e97011e38ec055850d0056154c347920d1cc216dc053827122ca25641a3895c80d339c405580731d1a3a4404987e90e4e20640348e9907da17ec2ce84650a0e170a034c08f1c7601cc7468069022f00048b240699ce2024c3f4871d0eaa43240478e3b01561434077807101923944091805700d23984074811701f25002047ce7100e63a34128808f0ab6155c0218e9907aa3a444f483f51d1e15f4029408f9ce20944077802b00e63a3422183ab11e21d443a68e910e4a1f3c3b7881307aa3a642fd911b1836170c2e282a9076a023c2cd81dd066e4f8c41782e9084901ce03983b11a51045e07485d312b103a633280bd8002013a039ce71070601cc1d18241148a3a3a03ac3e107ae3a5c2978e9080db39c4036884d048201ca036c06d048227d2039ce8d07463a3c1608c9f1c7501b61f183d51ba23a4427c800f037e38ea034ccd904f24fea029c259000246ca027c06900a6013c49e806d09fd013e03485f700a645a4036804f0542255c25582a100ea49e41b68ac712ba253408f816280a701b4034804f03e621341b4859122b212740298073052a0d0c19d85fb13d901ce034884d0b22127402781f306d245640368a5d14c60d0c19d8163023e2952034c04f22be009c034804f14be21349018591093a30d444e4069a4f2013a013c0270b2a013c62f802106020084039895b052601a45484073809e0084039895706da01d2039c04f052601cc0348a8d06da)) (q (ReplayFast.packedGroup 6 0x54c89b81f501a60d5c0804015804e2b64027915f0196085c06c9137002a081c5654015809e032c10b8541002a009c56c915f01b244dc38491d715822b7c55b89cb0612048c32e40d995be009c56c807d009e457c55b89cb0612078c0918acf04522b2ca35826081972b7c0138ad900fa013c8af8ab713960c242a08833121218fc36c8acb018e25645729137223e038c56040c7804e2b648af8adf156e272c1848acb0952051c09180a301660cbc586863b0ec101f64e5807d153a009c56c915f156e0bec0b180c7159612cc00384b115bd031e0138ad922be2adc56f85df15c2478455b86f7141a256203eca9d00fa2b7c321802715b2272c0a2915f156e0bec2588007096602ce09b8ae1004e2b644e58adf09621bc40f88acb014613b409f80c70281028e0f1802715b20d848d7879900e21f848eb9397158101f60138ad922be44dc55b8a9d13960bec0f1813715c21bc40f880b515be13b409f80c7155205041b085750f2a08743c482891782098c0518a6f02d616d42638ad2804f2b7c0138163158e032c55b402781b225640078a8f1396077c013807d06ba02cc1ca9159055212bc570876b0f36134c08287fd0ff21fec3c087890e7a0cec55491ed028606d4930827902564a7497e407d81b225640078ab700fa2b7a078c2ab0566498455440d981ce143c0d0407d86ba01f489b83090269032e9b5807d8a1e0d74043807d02c6133c56980cb010e0d7403e8163099e2b4c05a913704d24f7203ec50f026e2b842668ad301b201f489b40d98a1e032e00791c912fd021e04384ad1395021e1ae854125224674896804f0ffa0cbc0a0828b027a2a74a1582b3163e2b2c0788229226e04d404380cb02520b6c10b8741270e0364586413d939604f456f414186ba2794554813706662b8209ed19d0ffa20b437e85f482772adc1af8ab71396046e65b8ade821b29742a48a5d00422ed204dc0010b2101d6861810d05ce01d2012c13500490156055811a8027004c04d403d807a015209ac00f160d009e120802681bb12cc06e400b8b9e002a051c0a30bb904be097884d00020ef2097d337170a006c225804124ae29cc2af83290bd61174231816505ba4f0c8d087610969049615982ee823b0d2c18d82e08233132c28786730c7627fc08c8b3304d20fda08cc673002e25fc922869b14a618e441140f981d6350204dc023013622fa026c0f902321994026411981f252fc29a9137028204643b1813b0d31046607c8535226e013c05a814105ba046443186990e862b94115832281f303e489b80b50c921754a65804e81f3013407c81a0809b02d4026811d000229c208ed1370276218a06bc95d139e2b844528ae2816f013c6b140b380422b7a057c11d129500969ca89ca801f02d45cd804f004a465c007805b045a46fc057802100a65364053856309ea52d419f8248801f0dbc02d80b3016a013c01292c9024a2e6c115821d01ae11bc8a6802114ca001c25a835b02c6003c4208ae311be2ae2059c05b06de03fc0558125139a190c01089cb016a46fc131804f173608ac10e80d7004a11bc4c380b3016e27148d4877f10561982059c9c1139e058c05985a127d21e643ce87950f021cfc3c491a905d647b44e281b1137e065489484d1139211b44e3412580b6453405a804f004a008454e841d1535048e37b86f3156d047654b82a31539046e09484cb03160c9208bc1bd2a010226044859482231584a6c410b8912333491f92e107320f3c0be41078afa4e3a07dd46301e71594077c57d00d903ae12782531ac903a62af806c80d32b5c4f2400f95b22adc9f18ae0800f03a46c38007204227d400784f9048200047dc8f1901d60f541eb83d3208e383c82285570bf603cc01a889b27c241240c5846b0055001e7dc80e91b0e016c0039047035e08047b4884d0482097c78c810b0e921d5403493fd226d01a67b480e91b0e09dc9268c6b26f240b2003c0e91b0e0854003825d00d2463a003c5fb070603a46c38f6901de3c6461c800701f64de47c49035080a0f24926921e81df03a46c382c116d503a608880e900063ee407483e3208e0f5c81a859d087e3c642fd83e1208a0b5416c8453202a00ac81e8695031a12e42e2817b09b1024e04994ee81d303a408d904681d301c40838fb90b22000412080e91e32383c07783d50a1a40d44ac841313d103be03885910002041c12080e91e32383c10a90210aba0e9c62a902d0642478c7c440e99c1e03bc08d9047035e01c408b825b1f7214344ac817512924d545d2927901d1046e7dc80710b220004286838e822f361c47383ab231240b2088c3b1204102067d7818d1f75007600e856101c9007600e87cb048215fc20c81cf010203f62b1806c810300ac01d80811a7e327c6bf4081876a0eac1d89021204e3c4480e92bb04fa4d3480f87490e9e1f4c04040f586b2358a072c57f00d9037e01e88ac807700ec01c93a481bb13740f440a78a7614cc036409f866201b2049d4d70b29023e367851c80e700e4980404b80e6012c0018001035e013c1ef8461063901ce03f8003009617dc00089f522ca013c5bf8d751ae634f46b28d1311c643ea025c59500fe00042b1858d0afe0114025805104c1012e0008b5b0ac616342bf800300fe25445ba857d0af601140258017141601cc23084550926129468d93ef12b1) (ReplayFast.packedGroup 6 0x366c286808c801300d40048d9c806b00446b2809b01e100260638d170aae00d404380090fd6311402a85a4810f082c0438d7c818f0f8c6cd8d650bf6155c10583d71b26444c40c87531afa03ac043934d0011015602a8d16810f350407c84611b2e021c6cc846b08aa36746ca86570d1e181c148408787c20f4c0814075810a436a005c00b05aa0b4c163805b01fe450424d800304820064007805b00ea39d41d88d2680eb016c07380871ace3d4c03a8fa2810f021c02d83b1018d00660108018818f14246b0408780b635d41d88fd680330064035d02501e23ec200cc05b001e2af2005c0190016034a00cc0c700d60084005801900b620d445d8086818f016ca2e406b80b649ba005d1590ad6080c08c84f5113e456435786a70ad6080c163870f07821fbc29f806b06ea0f742d5800b040a0414063411989ea227c35786a70042173c38783cd06f6224c06340d3804215ac069410580420e4c02d8105082645240bf4117804200642b5917d12d5044e0108027083a0e82082c0210811031647d8986812b127c343868d26c902360428094801b003404691110189040e68b89851b2503960428600811349344bf4085835e174c2e8807d004200042ff8011013e213407283e307aa0f7c2309165010a299c09088e10112457c08e804a81cb00042e8815e81c305fc20a892081b3085c41940d5930e001a05ac00114cd025604a801f034102562b48546811300848f381a501b1003e0078089012a07cc8af80d4812b02240108027083a104c45989ef150d022601080b5004e0254070805b012a0084013857d0dd207d404440e18fde104c543409580b6013c0f98aef06ae052408188bb270a1b448af8395017e1f0c41983d9058e0b4c04a88d90199031e50480c681871bec0918ab8814b158c0724099917644d41ec408f8a2e045c28c4089883a22ca037c2e305c20cec9704023a2ba4cdc064856506d62f241b483950d2e1b440dd82f5004614a4053806d009621bc2be80d700ca061c9e8946080cb009ca0d880508460642011c36903720dac36780c90d2e0e548bc8bc90aca008c195896b0bb2219c02583ea804703241b586d106d206ec17a82df00462dd41624023814e0b7c15e802301920dac368836903760bd4032821725c206f48ae93370aca127c2a7804b00de11ca032c5650b1e28f410d4061802215840538453082d004e28b85190da24b6a008c44908be022400083ef0196158402980a727be116c2bf8065002249ac1f883e700260f440308213051d01860e281bd011e1312008c0890002158408c81050022258422d845f07de032c030861301c20fc2030c089000204144c08011802204640828089000244da008c065096601940448001020a005c22d856127be029c224845f07de032c1f883e7013a004423181f122a2030c3679335014a0f440d3861305962902008c0890196000422d845f07e20f9c04e8065014e047c1e88011077e1382008c0890002041400b845b0892032c22f83f107ce0274053811f07a249f408c80530afe0fbc24e85610c4a10040088099162a044c53682cb00c1026608d8413082a026208fc08901960004082845b08be0fc41f785610c260386070896328c5046e4b68421165504668af806580a615ec224808900020fbc082856127be01944bf403b807638fa044c0890ac2117c0af4109948222d2082c0210b2a00841f7805b0ac2014c2bf850d0172536416c82cf15de22ec88188490892049a077c0b71ac603bc6c58101800203c62fd801481df032c05b40e985a600aa071c553082103762b180ee81b31e9447040d3a8da175c2d5811e819b06bc053855f1849032e00082310bd502ce453810881574fbc01340a384760eca043c56b296e230203ec57d01d101e630486910b81009e0138ae101462b6456f86f500fa2b2c32089cb094607944618087156e02ac26584f709c652740b18ad30ffa1fe4334816900f21f8441687e7090e12f457f8a9d06da2aa40da82f9032615cc47e40ab816602aa063c4b5000d02ce0438ab7004e2b840518ad915be1bd403e8acb0c82272c25181470a820c0c1858a9d14be0db43fb8aa9151e0d3c05981630bb6134c0b387f913721e240c9827f23d902ce43d91390686537c0b7886a8157028c56c8adf0dea01f456589cb03ca2372043cadf139601f45658015196d009e93c80a3004e150409c81a0804f028c56c8163010e134c267802715c1021e55b807d1596272c2518015231a04ec04340a3939601f4565801522be046c55b407d9396028c56c93b900fa028c02d922507ed028e03e84ed09664cca03ec16303b201f457080a3156e2c340638a9d05f6032c56c80ab0165032e2698086815700548fa879d0f260d8c2688caf097a02ac04385bb077225a456c40c795be01f45708163002a028c55b91f50f3a1ffc2ed830915b212cc06e90ef0f2e2b4a059c0dd15a5028e8af807d15c22b640b18adf0bb61fe43c487fd105a217437780a30bea2a72051c0f1220901f603e8ad9096613aa03ecadf02c61be4287801500fa200c3cf912b156e45640d0407d895e076428980cd004f0464569401580fa009c56c804f22be00540518ae501b644da051c02715b201f48af8adf156e272c184801501962b2c2548641028e048c06380b301461b6458688af13c9032e8af804f159e))) (q (q (ReplayFast.packedGroup 6 0x3d6c39584b900ae093438c8fe500f60f5c076401b8002005400c856329b100667de80151ae63f5400c8f0504a6327a00cc0011d023ef400a80111ff22de4083857d1faa35cc0ac856501920ffc284834d021e3eac0858fea802b2134120825f008a01dc782400580220c12000c005000204ca002c01b000a06cc014400580020014060823900290016000801b0b22013c00280190e0e44cc03a811d018206eca7f8651277a00c200cc00100360062018cd67189634f2014c001021a00163828075000221340538705000a0214072804f0bca03f446989dd28c5006631980c100110016000884d000200140338029022a033c00c91d2805302f4002806700023ec453385650b7100660008105025a04a415a8539083e039a002c001070e041405a809f000a1c140908a58802b2134004400d801a00247d8804f04ba000403580df22be02ac92680c6801b0114004c00d1afe02346c580091a7e01448a181011ac5002607780091a2a00346bf808d002a363451f80191b1500260068d7f011a00540778d8d147e362c0148009023e0f5c0158d8300724b92014c00d1afe00a468a80ef000500a60148d3f001a35fc0468d8b1aba167c00a80ef1b1a28fc8e640299aba00240748009002a00346bf808d005228fc01b4029802a36240068d7f0052360c01888170e4a00cc1eb8d148067062c01992c0806300c40044029801200a4018c031006f0b546c64031801a35fc0468d8b002a36243d98d628053002400a8d89001a35fc40888170f5e1fcc61d84b91b0a111c003851112e2345416a8002801300a40778d8d001a35fc0468d8b0062360c00a8d89001234fc039802b00ba11546c24029801a35fc07780370056000c0144037806200540068d7f011a045c1f64031801200346bf803100560f5c00a8d891a2a063c0068d7f011a362c34a8461000e144426d87f50e4e45c40584031801a35fc07783d7005336340068d7f011a362c00a8d891a2a45c4362401581de00346bf8467002a00ac0068d7f011a362c6c685531a2a00cc1e98d831ac645c415f4015801a0f846bf400d8e06005400680311b1500560068d8b002a13d40848028802b00346c58015006302140554015802a00346c580df23de1c0c014c0850256011c6b1401581de36346c4800d1b16037c2878683002a345452387a910361fc426d8971031e00ac00482d31a7e22141648d76802b00346c580df09e6021438180d301b247bc04b811b1ac500360068703002a012468a8037005236241c287a7102600c441d404980920032014c00d0052012608b8702805300a46c1859d001a3454234916d1b1a1e9c40990c700120b4c3814029870602dc00683db08d2363468a916d0f52206c1668d7700f20b4c004401585b23632006c383027202dc0158d7f172e0054004800d1a2a02441318029026d00560158d7f01ee3454006c0b71afe295c015813b00ce35540778d8d21ee1e8c3d687a90f4e1ccc40d8813001a15bc004400d81de36346b180490aaa0dcc00a82c71aee003430482210b7a170209dc49b016d0246048813981de3632048cd5d012200ac09c80b6812334546ae80910b3e35fc87b8ab117521e8c8648353268904e616682d31aee099c00440b79a7e02dc6588d7e826f0b1c6bb40c38bee030a09ac0850bd504be042886e825b021423e412b810a1992094c08524fd041604294b28143028402a405b825a016a014c55300510136042804c80bf041402740198aae43ec02f91cc802f006400b841516b900662108413003104268af80df810a0462023d1ab018d00f604583f08077037c01e803a801f003c084400b8016011a046c00b01190036005800c8113002c04440e180160382032c00b00c901860078060824f002c09740ab801602aa026c00b0099048e005941a815f002c05740d78016035a022c00b0089047e00592fa807f002c01f411d801605ca08dc00b03fd046600581a08117002c045411780160862089c00f070104160058ae48207002c9a840ff801e29b207dc00b15f103e6007887081e3003c48240eb801629ea067c00b019d039e005830681b3002c24740d380161762068c00b01a1031e00591368183002c5bf40bf80162eaa05cc00f1065026e00593548133002c87c40958016497a040c00b12b901fe005895680d3002c48f405b8016253a02ac00f0a9d008600589488033002c4c140178016266a007c0170017003c00c800b0136016c0f9938501fe052404c86d1017e194a00cc395001f003c02a8112801f0064007845f00fd003e00c802100a2002c02a805b000e01a416c802b001e02542328081031101a603f80188043016c04d8261014a0066034801900b6008404940698032002c1ca800f00aa016c01080ff117603047d7811700d1026e0108594810f4c3c2d889e281073ec477d82531acd0156043805522ca4f6436986d10c7a117c25984e923c2003c005915d0406008428683d707c602e429f80d901060bf41b24087801e015402d80fa80ab0154043858700b607d4374408780aa029402d800f28c5015602d802104c2165201ac05b24ad00260048d65009e000400a4009806a35942fd8d9b0196002201acd650bee17ec6cd800f118e02343ad4009801235046b2800f010a013c011825b010a00540ba9354801335f40758009193e363a004c0c70012) (ReplayFast.packedGroup 5 0x31e406e80a700c203fc2528077000e00544c38697009d000e0078045014a158c00180bb01ba03f402b80a7006e012c16380ff001603d44c3915f067601ec137400b809e0a3405081cb0676126406a40038032002c226800f014a000c06f80cd0026261a001c0a5001601442b1891d001e0064226803d008a000c0218023005e0dc40168e7c805f009c04d806b22be49e4563807f004202040348163095a2982011c0271a4e34c46998d3501361a3c8af927911d1000e0138003014a002c0288563123a003c05d82410032113401e8045005e017404d915f24f22b1c01181230092058c163806509a635e46dd8d1d108e356202ec3711ade00b46ba402f82b201a4035831d058e021c0168f5d005e0172043cf57005e3e9a016c65713990066005844d007a003c0228051014a158c0038009005600b40ad8069123a000c035808d1f7e00ac00c8fbb1be63df4a6980ad01c5002e01e800f08e20f842b180a500a20f7c1e9811309d201145328d1b0015003e018844700a2004401e856301ba015c02582c7001e0002018c0a5008a0984018403d814a11ac022802900960b4c13040159f8a3fbc34a80148037117400d84610079006e093801a810b011c00a4075800212cc2e54073804e01e401c8841004901b627883f080cb370c0c58d2080bb0b1c16a80a8803f47440de801f0002175402e401f803e13bc1f383f100da1c04537833f00c901b6a1491d1037a01cc00f84ef07e213cc1f3809d012a005a032d20f2412021a02fc0f324f501667e886571fad013e023915f00c900ce114804722be019a018c04f002f005c36180311ade0eac06e8fda8063005c36180dd0751005e00b946301e6005ca318067096602cc014401780ce00442b1808d002a457c02c845900a200c4014838b075601b400480330af6261c00b9343017101662b180748063457c0088563011a005402f845900a200a4079805900da3ecc018857b130e005c991814b01f1000600080aa80fb0004088407b80020222011c001004501960008064804f000401340258002009203cc001015d01de00080d680eb0004a6c405b8002016a039c001023501ae000826c80cf000408c405f8002032202ec0010c25015e0008b74809b000402f4049800203ea023c001018d00e600080be806f00049ef401780020fdc00f8001002d00ce6ba868f1ae100c67f0868f1fb900a600085948037022c0cc800101260b4c06f915f08c2013403e9462802b006c00a8d72803700641d88fd5076a11847f84019802a35cc00c83b51fe100660008e81002a35cc7de8159005a006400d844708be11647f58ff91fea043c06481310b0a)) (q (ReplayFast.packedGroup 4 0x82c0088261001a2f1c00c400d8482082c000800505a200ec106874d102609842bf86170ac201542cc801101960aac1598163008e02141b88557138226fc14c85c6800b0024105800104c200540068bc706d61b4c1b481bd22be0012006c20b00120b8c00d80151792457c1b6820b000209840198a65001a3f1200ac015041600041308bc700120b8c00d8019808e518200ac00904160b8c00d80011846011c033801f03a10036013810308462a9a004c2c905960084004800119621642004c0010042082c01d8019001200a410680690e9e1e1c00a8027004a0a6c239800b0fee01ba004c00d0012368c0ae8d2c8043008406f801f026900860008027002e019c2fd915f00ea021200cc0010416020c128824f001100561058001005209841b88fb11cea01647eb8fd110520c341d28fcf05ca028a006d14b26d90006033915f000200d403180990036075c014804100e213a464f808f0a2e1b4405c800c8027009401c807900b612c440e400f884203aa000c0a70002037c00f812e8003075c014820b001e0b8c12e8003004e019c000803f003e457c926806d0136031436f400f80ce00a412e807122be0044029857d09d2312c009808f001b0384006400b804e10840104005881a0342001c0310006119400780a50ac6001416a82cf0196) (q (ReplayFast.packedGroup 3 0xc000933700bd005e01c84b1004900561978154801f003c013400d84ee011a005d22f0015002606d800a8003000477c40058452002a000c029000a0004105800d04c202cc10e8009090653fc88282dd002e06dc19d8072801b0084001800106fd0026000820b00f900160018029000a0024000820b04c208b4114801505a2158400694c1003a12fc4c340158012082c17180050002098411580150efa03c200ac0050416000413082290012015c524400d85760154179826b119a47ea002c005027e082c0008005001245e41718011004e011c1b8842100d1001601480090002082c130857f000a158425f8001000a) (ReplayFast.packedGroup 2 0xce457c01480010006001400b8006800b261c053800480070004007800700062402000c00f0002009401c80270186006c0158011093a029c00280790026016c3218b4302ae005489d4005801a0134002800b0396002409282728003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31562 : (runProg 6 (evenMask 217) (s31562,get4 s31562 0) p31562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h76 h86 h88 h90 h92 h100 h102 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7591,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5033 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,Z6153,Z2003,Z2003⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6958 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4116 u76 76) u124 124),Z7783,(R Z188 u76 76)⟩,⟨Z1155,(R (R Z5314 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2203,(R Z6378 u88 88),Z2203,Z2203⟩,⟨Z3175,(R Z7093 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4678,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1403,Z5603,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6687,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7210 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,(R Z4881 u124 124),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5931,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6820 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7406 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3845,(R Z7647 u92 92),(R u65 Z27 65)⟩,⟨Z937,Z5069,Z937,Z937⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6203,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u113 Z2958 113),Z7005,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4191 u22 22) u86 86),Z7836,(R u65 Z233 65)⟩,⟨Z1201,(R (R Z5351 u22 22) u86 86),Z1201,Z1201⟩,⟨Z2248,(R Z6458 u92 92),Z2248,Z2248⟩,⟨Z3208,Z7120,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z449 65),(R Z4738 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5706,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6730,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z7238,Z3375,Z3375⟩⟩,⟨⟨Z717,(R Z4908 u76 76),Z717,Z717⟩,⟨Z1817,Z5994,Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6842,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3620,(R (R Z7489 u88 88) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7676 u92 92),(R u65 Z63 65)⟩,⟨Z970,Z5145,Z970,Z970⟩,⟨Z2125,Z6254,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z7044,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4300 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1277,(R (R Z5394 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2342,Z6539,Z2342,Z2342⟩,⟨Z3229,Z7141,Z3229,Z3229⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4776,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1536,(R Z5752 u124 124),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6753,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7278,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),Z6031,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),Z6879,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3670,(R Z7512 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,Z7735,(R u65 Z117 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R (R Z5206 u22 22) u86 86) u124 124),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u106 Z2177 106),Z6311,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3096 u52 52),(R Z7070 u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5416 u22 22) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2377,Z6583,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z7169,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z588,(R Z4811 u124 124),Z588,Z588⟩,⟨Z1629,Z5853,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6793 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3514,(R Z7332 u92 92),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z763 15),(R Z4986 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1968 102),Z6098,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),Z6899,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R Z7538 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3771,Z7626,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5043 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z6170,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6973 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4132,Z7789,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5321 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R Z6394 u88 88),Z2217,Z2217⟩,⟨Z3186,Z7106,Z3186,Z3186⟩⟩,⟨⟨(R u1 Z408 1),Z4694,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5607,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7215 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z688,Z4891,Z688,Z688⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5962,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u116 Z2680 116),(R Z6825 u92 92),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3589,(R Z7429 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7652 u92 92),Z35⟩,⟨Z948,(R (R Z5077 u22 22) u86 86),Z948,Z948⟩,⟨(R Z2104 u42 42),Z6215,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2986 u42 42),Z7025,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z244,(R (R Z4262 u22 22) u86 86),Z7848,Z244⟩,⟨(R Z1208 u22 22),(R (R Z5360 u22 22) u86 86),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2252,(R Z6478 u92 92),Z2252,Z2252⟩,⟨Z3214,Z7126,Z3214,Z3214⟩⟩,⟨⟨Z459,(R (R Z4749 u76 76) u124 124),Z459,Z459⟩,⟨Z1496,Z5728,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6736 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,Z7251,Z3412,Z3412⟩⟩,⟨⟨Z721,(R Z4917 u76 76),Z721,Z721⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6007,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2731 113),Z6851,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R Z7497 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7681 u92 92),(R u65 Z67 65)⟩,⟨Z975,Z5183,Z975,Z975⟩,⟨(R u106 Z2165 106),Z6270,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3056 127),Z7049,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4304 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1320 90),(R (R Z5404 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6550,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7147,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4784 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1545 90),(R Z5826 u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2537 113),Z6758,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z7286,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z6042,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6885,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3690,(R Z7520 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u76 76),Z7743,(R u65 Z128 65)⟩,⟨Z1063,(R Z5245 u124 124),Z1063,Z1063⟩,⟨(R u106 Z2181 106),Z6336,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3127 63),Z7077,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z356,Z4484,Z356,Z356⟩,⟨Z1364,Z5453,Z1364,Z1364⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6599,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3263 127),Z7178,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4838,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5857,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2573 113),(R Z6797 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3536,(R Z7338 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z767 15),(R Z4991 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6106,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6908,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,(R Z7552 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7635 u92 92),(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R Z5050 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6186 u92 92),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2940 113),(R Z6978 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,Z7796,(R u1 Z200 1)⟩,⟨Z1187,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1187,Z1187⟩,⟨Z2235,Z6406,Z2235,Z2235⟩,⟨Z3195,(R Z7110 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z424 1),Z4712,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1452,Z5643,Z1452,Z1452⟩,⟨(R u40 Z2465 40),Z6714,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3324,(R Z7228 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z693,Z4897,Z693,Z693⟩,⟨(R u36 Z1774 36),Z5970,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6830,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3603,Z7448,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7658 u92 92),(R u1 Z39 1)⟩,⟨Z952,(R (R Z5084 u22 22) u86 86),Z952,Z952⟩,⟨Z2109,Z6227,Z2109,Z2109⟩,⟨(R (R Z2991 u26 26) u42 42),Z7036,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4268 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1260 u26 26),(R (R Z5367 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u36 Z2262 36),Z6510,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3220,Z7131,Z3220,Z3220⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4757,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1503,Z5738,Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6743,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7256,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R Z4924 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6014,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2739 113),Z6858,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R (R Z7502 u88 88) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3986 u22 22) u86 86),Z7688,(R u65 Z71 65)⟩,⟨Z982,(R (R Z5193 u22 22) u86 86),Z982,Z982⟩,⟨(R u106 Z2169 106),Z6280,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3063 127),(R Z7056 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4312 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,Z6556,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7158,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4791 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5830 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6763,Z2541,Z2541⟩,⟨Z3495,(R (R Z7308 u88 88) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R Z4953 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6058,Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R Z6889 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3696,(R Z7526 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4078 u76 76),Z7759,Z141⟩,⟨(R Z1072 u86 86),Z5286,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2185 106),(R (R Z6353 u88 88) u92 92),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3152 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4508 u124 124),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1389 u92 92),(R Z5504 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2389 102),Z6627,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),Z7192,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4855,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z5863,Z1659,Z1659⟩,⟨Z2594,(R Z6802 u88 88),Z2594,Z2594⟩,⟨Z3551,Z7372,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z788 79),(R Z5007 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6125,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6920 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3746,(R Z7559 u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R Z7641 u92 92),(R u65 Z23 65)⟩,⟨(R u90 Z905 90),(R (R Z5054 u76 76) u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u40 Z2039 40),Z6197,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2952 113),Z6987,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4184 u124 124),Z7811,(R u65 Z225 65)⟩,⟨Z1191,(R (R Z5344 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2240,Z6447,Z2240,Z2240⟩,⟨Z3199,(R Z7116 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),(R Z4732 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,Z5660,Z1479,Z1479⟩,⟨(R Z2502 u104 104),Z6725,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3352,(R Z7233 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4901 u124 124),Z705,Z705⟩,⟨(R Z1812 u100 100),(R Z5982 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6835,Z2700,Z2700⟩,⟨Z3616,Z7460,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7665 u92 92),(R u1 Z43 1)⟩,⟨Z965,Z5116,Z965,Z965⟩,⟨(R u106 Z2115 106),(R Z6238 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),Z7040,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4284 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1267 90),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,Z6531,Z2300,Z2300⟩,⟨Z3225,Z7136,Z3225,Z3225⟩⟩,⟨⟨(R u106 Z492 106),(R Z4766 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5747,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),Z6748,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3437,Z7261,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4935 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6023,Z1871,Z1871⟩,⟨Z2750,Z6873,Z2750,Z2750⟩,⟨Z3663,(R (R Z7507 u88 88) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,Z7719,(R u1 Z92 1)⟩,⟨Z999,(R (R Z5200 u22 22) u86 86),Z999,Z999⟩,⟨(R u106 Z2173 106),Z6298,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3092 u52 52),Z7063,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4426,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6566,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),Z7163,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,(R (R Z4796 u22 22) u86 86),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5834,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6775,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R Z7316 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4964 u76 76) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1958 102),Z6078,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2806,Z6893,Z2806,Z2806⟩,⟨Z3704,(R Z7533 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4104 u76 76),Z7770,(R u36 Z161 36)⟩,⟨Z1130,Z5299,Z1130,Z1130⟩,⟨Z2189,(R Z6363 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z7087 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z390,Z4630,Z390,Z390⟩,⟨Z1399,Z5593,Z1399,Z1399⟩,⟨(R u106 Z2393 106),Z6670,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3272 63),(R (R Z7203 u88 88) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4877,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5869 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6814,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3559,Z7391,Z3559,Z3559⟩⟩,⟨⟨(R Z810 u76 76),(R Z5011 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u40 Z1981 40),Z6134,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u40 Z2869 40),(R Z6953 u88 88),(R u40 Z2869 40),(R u40 Z2869 40)⟩,⟨Z3758,(R Z7566 u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7592,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5034 u76 76) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨Z2912,Z6970,Z2912,Z2912⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4120 u76 76),Z7785,(R (R Z189 u76 76) u100 100)⟩,⟨Z1167,(R (R Z5315 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2204,(R Z6379 u88 88),Z2204,Z2204⟩,⟨Z3177,(R Z7094 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4680,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1404,Z5604,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6695,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7211 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z676,Z4882,Z676,Z676⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6821 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z7422,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R Z7648 u92 92),(R u65 Z28 65)⟩,⟨Z939,(R (R Z5073 u22 22) u86 86),Z939,Z939⟩,⟨(R u40 Z2050 40),Z6210,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,Z7008,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4254 u22 22) u86 86),Z7842,(R u65 Z237 65)⟩,⟨Z1202,(R (R Z5352 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2249,(R Z6470 u92 92),Z2249,Z2249⟩,⟨Z3210,Z7122,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z450 65),(R Z4740 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5707 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6731,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3376,Z7246,Z3376,Z3376⟩⟩,⟨⟨Z718,(R Z4909 u76 76),Z718,Z718⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5996,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2719 49),Z6843,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,(R Z7491 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7677 u92 92),(R u65 Z64 65)⟩,⟨Z971,(R Z5146 u124 124),Z971,Z971⟩,⟨Z2135,Z6255,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z7045,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4301 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1280,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1280,Z1280⟩,⟨Z2343,Z6540,Z2343,Z2343⟩,⟨(R u63 Z3233 63),Z7143,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨(R u90 Z1538 90),Z5823,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),Z6754,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,Z7281,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),Z6034,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6880,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,(R Z7513 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4052 u76 76),Z7736,(R u65 Z118 65)⟩,⟨Z1023,(R (R Z5207 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u106 Z2178 106),Z6326,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3097 u52 52),Z7071,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4462 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R (R Z5417 u22 22) u86 86) u124 124),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6584,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3259 127),Z7172,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z590,Z4827,Z590,Z590⟩,⟨Z1630,Z5854,Z1630,Z1630⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6794 u88 88) u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3517,(R Z7333 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z764 15),(R Z4987 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1969 102),Z6099,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),Z6900,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,(R Z7541 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7629,(R u1 Z9 1)⟩,⟨Z864,(R Z5044 u76 76),Z864,Z864⟩,⟨(R Z2027 u104 104),Z6174,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2926 49),(R Z6974 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4140,Z7790,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z5322 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,(R Z6398 u88 88),Z2223,Z2223⟩,⟨Z3188,(R Z7107 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z411 1),Z4696,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1414,Z5628,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6710,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u124 124),Z7217,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z689,Z4893,Z689,Z689⟩,⟨Z1765,Z5963,Z1765,Z1765⟩,⟨(R u116 Z2686 116),(R Z6827 u92 92),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3591,(R Z7430 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R Z7654 u92 92),(R u1 Z36 1)⟩,⟨Z949,(R (R Z5080 u22 22) u86 86),Z949,Z949⟩,⟨(R Z2105 u42 42),Z6218,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2987 u26 26),Z7027,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z247,(R (R Z4263 u22 22) u86 86),Z7851,Z247⟩,⟨Z1235,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1235,Z1235⟩,⟨(R u36 Z2259 36),(R Z6486 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3216,Z7127,Z3216,Z3216⟩⟩,⟨⟨Z460,(R Z4750 u76 76),Z460,Z460⟩,⟨Z1497,Z5729,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6737,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3413,Z7252,Z3413,Z3413⟩⟩,⟨⟨Z722,(R (R Z4919 u76 76) u124 124),Z722,Z722⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6010,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2732 113),Z6854,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7499 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R Z7683 u92 92),(R u65 Z68 65)⟩,⟨Z976,(R Z5188 u124 124),Z976,Z976⟩,⟨(R u106 Z2166 106),Z6274,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3057 127),Z7051,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1321 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,Z6551,Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z7148,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4786 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1550 u86 86),Z5827,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2538 113),Z6759,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R Z6046 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,Z6886,Z2781,Z2781⟩,⟨Z3691,(R Z7521 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u76 76),Z7754,(R u65 Z129 65)⟩,⟨Z1064,Z5260,Z1064,Z1064⟩,⟨(R u106 Z2182 106),Z6342,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3128 63),Z7078,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4492,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1366,(R Z5462 u124 124),Z1366,Z1366⟩,⟨(R u106 Z2386 106),Z6609,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3264,Z7183,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4848,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5860 u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2574 113),(R Z6798 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3545,(R Z7341 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z768 15),(R Z5001 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6110,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6911,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,(R Z7555 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7637 u92 92),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R Z5051 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6190,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2943 113),(R Z6980 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,Z7803,(R u1 Z201 1)⟩,⟨Z1188,(R (R Z5326 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨Z3196,(R Z7112 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4716 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5647,Z1470,Z1470⟩,⟨Z2477,(R Z6717 u88 88),Z2477,Z2477⟩,⟨Z3325,(R Z7229 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z694,Z4898,Z694,Z694⟩,⟨Z1791,(R Z5974 u88 88),Z1791,Z1791⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6831,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3613,Z7449,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7659 u92 92),(R u1 Z40 1)⟩,⟨Z960,(R (R Z5085 u22 22) u86 86),Z960,Z960⟩,⟨(R u106 Z2110 106),Z6230,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),Z7037,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4270 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2269 106),Z6518,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3221,Z7132,Z3221,Z3221⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4763,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1504,Z5739,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6744,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7257,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z4926 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1833 36),Z6015,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2743 113),Z6861,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,(R (R Z7503 u88 88) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3988 u22 22) u86 86),Z7692,Z87⟩,⟨Z984,(R (R Z5195 u22 22) u86 86),Z984,Z984⟩,⟨(R u106 Z2170 106),Z6286,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3075,Z7057,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z328 79),Z4320,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1331 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2364,Z6562,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7159,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4793 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6765 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7310 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R Z4955 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),Z6062,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2793 102),Z6890,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3697,(R Z7527 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z158,(R Z4080 u76 76),Z7761,Z158⟩,⟨(R Z1074 u86 86),Z5288,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2186 106),(R (R Z6354 u88 88) u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3153 127),(R Z7084 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u40 Z369 40),Z4512,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1390 u92 92),(R Z5506 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2390,Z6655,Z2390,Z2390⟩,⟨(R u63 Z3269 63),Z7197,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4856,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5864 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6804 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3553,Z7386,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z792 79),(R Z5008 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6947 u88 88) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3747,(R Z7560 u88 88),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7642 u92 92),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R Z5055 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u40 Z2040 40),Z6198,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6996,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4188,Z7814,(R u65 Z226 65)⟩,⟨Z1192,(R (R Z5348 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2241,(R Z6450 u92 92),Z2241,Z2241⟩,⟨Z3200,(R Z7117 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R Z5661 u124 124),Z1480,Z1480⟩,⟨Z2503,Z6726,Z2503,Z2503⟩,⟨Z3357,(R Z7234 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z708,Z4902,Z708,Z708⟩,⟨(R Z1813 u100 100),Z5986,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),Z6837,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3617,Z7479,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7666 u92 92),(R u1 Z44 1)⟩,⟨Z966,Z5135,Z966,Z966⟩,⟨(R u106 Z2116 106),Z6242,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7041 u92 92),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4292 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1268 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6534,Z2318,Z2318⟩,⟨Z3226,Z7137,Z3226,Z3226⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4767,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1527 90),(R Z5748 u124 124),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),Z6749,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,Z7263,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1891,Z6026,Z1891,Z1891⟩,⟨Z2753,Z6874,Z2753,Z2753⟩,⟨Z3665,(R (R Z7508 u88 88) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,Z7723,(R u1 Z104 1)⟩,⟨(R u116 Z1000 116),(R (R Z5202 u22 22) u86 86),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u106 Z2174 106),(R Z6302 u92 92),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3093 u52 52),Z7064,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6567,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z7165,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z580,(R (R (R Z4797 u22 22) u86 86) u124 124),Z580,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5835 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6778,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3503,(R Z7318 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z760 15),(R Z4965 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1959 102),Z6079,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),Z6895,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,(R Z7534 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z162,(R Z4108 u76 76),Z7771,Z162⟩,⟨Z1135,Z5303,Z1135,Z1135⟩,⟨Z2191,(R Z6364 u88 88),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z7089 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4634,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1400,(R Z5596 u124 124),Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z6671,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),(R Z7205 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4878,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5870,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6817,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3560,Z7397,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1983 40),Z6137,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2875 40),(R Z6954 u88 88),(R u40 Z2875 40),(R u40 Z2875 40)⟩,⟨Z3759,(R Z7567 u92 92),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,Z7596,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,Z6166,Z2016,Z2016⟩,⟨(R u49 Z2917 49),(R Z6971 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4126 u22 22) u86 86),Z7786,(R Z190 u100 100)⟩,⟨Z1168,(R (R Z5316 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2212,(R Z6386 u88 88),Z2212,Z2212⟩,⟨Z3182,Z7102,Z3182,Z3182⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4688 u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1411,Z5605,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6696,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7213 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z677,Z4889,Z677,Z677⟩,⟨(R (R Z1737 u38 38) u42 42),Z5958,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R Z6823 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z7423 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7650 u92 92),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5075 u22 22) u86 86),Z940,Z940⟩,⟨(R u40 (R Z2054 u38 38) 40),Z6211,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2965,Z7011,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4256 u22 22) u86 86),Z7844,(R u65 Z238 65)⟩,⟨(R Z1203 u22 22),(R (R Z5355 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u36 Z2250 36),(R Z6474 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3211,Z7123,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,Z5726,Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6732,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z7248,Z3378,Z3378⟩⟩,⟨⟨Z719,(R Z4910 u76 76),Z719,Z719⟩,⟨(R u36 Z1820 36),Z5998,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2724,Z6846,Z2724,Z2724⟩,⟨Z3633,(R Z7492 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R Z7678 u92 92),(R u65 Z65 65)⟩,⟨Z972,Z5167,Z972,Z972⟩,⟨(R u106 Z2163 106),Z6258,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u63 Z3036 63),Z7047,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4302 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R (R Z5396 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2344,Z6547,Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z7144,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4782 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),Z5824,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),Z6755,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,Z7283,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),Z6035,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6883,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3688,(R Z7517 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7739,(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z5218,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2179 106),Z6330,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,Z7072,Z3124,Z3124⟩⟩,⟨⟨Z349,(R Z4464 u124 124),Z349,Z349⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨(R u106 Z2381 106),Z6588,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),(R Z7174 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4835,Z618,Z618⟩,⟨Z1631,(R Z5855 u124 124),Z1631,Z1631⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6795 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3519,(R Z7334 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z765 15),(R Z4988 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1970 102),Z6102,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),(R Z6903 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3724,(R Z7544 u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7632,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5047 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z6178 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6976 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z194,Z4144,Z7792,Z194⟩,⟨(R Z1180 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,(R Z6399 u88 88),Z2224,Z2224⟩,⟨Z3189,(R Z7108 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z414 1),(R Z4704 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1418 u26 26),Z5629,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6711,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨Z690,Z4894,Z690,Z690⟩,⟨(R u36 Z1770 36),Z5966,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6828 u92 92),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3593,(R Z7432 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7655 u92 92),(R u1 Z37 1)⟩,⟨Z950,(R (R Z5082 u22 22) u86 86),Z950,Z950⟩,⟨(R Z2107 u42 42),Z6220,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7029,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4264 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1257 u26 26),(R (R Z5362 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u36 Z2260 36),(R Z6490 u92 92),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3217,Z7128,Z3217,Z3217⟩⟩,⟨⟨Z470,(R (R Z4752 u22 22) u86 86),Z470,Z470⟩,⟨Z1499,(R Z5730 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6738,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3415,Z7253,Z3415,Z3415⟩⟩,⟨⟨Z723,(R Z4920 u76 76),Z723,Z723⟩,⟨(R u36 Z1827 36),Z6011,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2733 113),Z6855,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7500 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3966 u124 124),(R Z7684 u92 92),(R u65 Z69 65)⟩,⟨Z978,Z5191,Z978,Z978⟩,⟨(R u106 Z2167 106),Z6276,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3061 127),Z7052,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1322 90),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2351,Z6554,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z7150,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4787 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5828,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),Z6760,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3491,Z7292,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),Z6050,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R Z6887 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3692,(R Z7522 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u76 76),Z7757,(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),Z5264,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2183 106),Z6346,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3140 63),Z7080,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,Z4496,Z365,Z365⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨(R u106 Z2387 106),Z6611,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3265 63),Z7186,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4851,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5861,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2575 113),(R Z6800 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3546,Z7357,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z786 79),(R Z5004 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6114 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6912,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3742,(R Z7556 u88 88),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R Z7638 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5052 u76 76) u124 124),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6194,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2946 113),(R Z6981 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4176,Z7808,(R u1 Z213 1)⟩,⟨Z1189,(R (R Z5340 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2237,Z6436,Z2237,Z2237⟩,⟨Z3197,(R Z7113 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),Z4720,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5648 u124 124),Z1471,Z1471⟩,⟨Z2492,(R Z6719 u92 92),Z2492,Z2492⟩,⟨Z3326,(R Z7230 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z695,(R Z4899 u124 124),Z695,Z695⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6833,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3614,Z7452,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7662 u92 92),(R u1 Z41 1)⟩,⟨Z961,(R (R (R Z5086 u22 22) u86 86) u124 124),Z961,Z961⟩,⟨(R u106 Z2112 106),Z6231,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u90 Z2998 90),Z7038,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4272 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R (R Z5369 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6526,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3223,Z7133,Z3223,Z3223⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4764,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1510,(R Z5741 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6746,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7259,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z737 15),(R Z4929 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6016,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2744 113),Z6862,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3654,(R (R Z7504 u88 88) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3992,Z7693,Z88⟩,⟨Z987,(R (R Z5196 u22 22) u86 86),Z987,Z987⟩,⟨(R u106 Z2171 106),Z6290,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3084,Z7060,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z331 79),Z4324,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1332 90),(R (R (R Z5410 u22 22) u86 86) u124 124),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6563,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z7161,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z568,(R (R Z4794 u22 22) u86 86),Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5832,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6767 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7311 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R Z4960 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1956 102),Z6063,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),Z6891,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3701,(R Z7529 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4098 u76 76),Z7762,(R u36 Z159 36)⟩,⟨Z1075,(R Z5290 u124 124),Z1075,Z1075⟩,⟨(R u106 Z2187 106),(R Z6358 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3154 127),(R Z7085 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4546 u124 124),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1392 u92 92),(R Z5508 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6660,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3270 63),Z7200,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4857 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5865,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6805 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3555,Z7388,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z793 79),(R Z5009 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1978 40),Z6130,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2855,(R Z6948 u88 88),Z2855,Z2855⟩,⟨Z3749,(R Z7562 u88 88),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7643 u92 92),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5056 u76 76) u124 124),Z917,Z917⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6199,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u113 Z2955 113),Z7003,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4189 u22 22) u86 86),Z7833,(R u65 Z227 65)⟩,⟨Z1199,(R (R Z5349 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2242,(R Z6454 u92 92),Z2242,Z2242⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,Z5681,Z1481,Z1481⟩,⟨(R Z2504 u104 104),Z6727,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3372,(R Z7236 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z711,(R Z4903 u124 124),Z711,Z711⟩,⟨(R Z1814 u100 100),Z5990,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),Z6838,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,Z7481,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7673 u92 92),(R u1 Z45 1)⟩,⟨Z967,(R Z5136 u124 124),Z967,Z967⟩,⟨(R u106 Z2119 106),(R Z6246 u92 92),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7042,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨Z284,(R (R Z4296 u22 22) u86 86),Z284,Z284⟩,⟨(R u90 Z1271 90),(R (R Z5392 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,Z6535,Z2319,Z2319⟩,⟨Z3227,Z7139,Z3227,Z3227⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4768 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1532 90),(R Z5750 u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),(R Z6750 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7264,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),Z6027,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z6876,Z2755,Z2755⟩,⟨Z3666,(R (R Z7510 u88 88) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,Z7726,(R u65 Z115 65)⟩,⟨(R u116 Z1006 116),(R (R Z5204 u22 22) u86 86),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u106 Z2175 106),Z6306,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3094,Z7066,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),Z4440,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5414 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u106 Z2375 106),Z6579,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3256 127),Z7166,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z581,(R (R Z4798 u22 22) u86 86),Z581,Z581⟩,⟨Z1606,Z5836,Z1606,Z1606⟩,⟨(R u49 Z2551 49),(R Z6781 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R Z7319 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),(R Z4980 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1960 102),Z6088,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6896,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,(R Z7535 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z173,(R Z4112 u76 76),Z7775,Z173⟩,⟨Z1136,Z5307,Z1136,Z1136⟩,⟨Z2192,(R Z6366 u88 88),Z2192,Z2192⟩,⟨(R u127 Z3165 127),(R Z7090 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4636,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1401,Z5597,Z1401,Z1401⟩,⟨Z2401,Z6673,Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z7206 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5872 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6818 u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3561,(R (R Z7399 u88 88) u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1989,Z6147,Z1989,Z1989⟩,⟨(R u116 Z2886 116),(R Z6955 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3760,(R Z7577 u92 92),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,Z7604,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z6167,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6972 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4128 u22 22) u86 86),Z7787,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z5319 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,(R Z6388 u88 88),Z2214,Z2214⟩,⟨Z3183,Z7103,Z3183,Z3183⟩⟩,⟨⟨Z406,Z4692,Z406,Z406⟩,⟨Z1412,(R Z5606 u124 124),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6699,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7214 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z686,Z4890,Z686,Z686⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5959,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2636 113),(R Z6824 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,(R Z7424 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R Z7651 u92 92),(R u65 Z34 65)⟩,⟨Z941,(R (R Z5076 u22 22) u86 86),Z941,Z941⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨Z2966,Z7022,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4261 u22 22) u86 86),Z7845,(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),(R (R Z5359 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u36 Z2251 36),(R Z6476 u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3212,Z7124,Z3212,Z3212⟩⟩,⟨⟨Z455,(R Z4748 u76 76),Z455,Z455⟩,⟨Z1495,Z5727,Z1495,Z1495⟩,⟨(R u49 Z2512 49),(R Z6734 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3380,Z7249,Z3380,Z3380⟩⟩,⟨⟨Z720,(R Z4916 u76 76),Z720,Z720⟩,⟨(R u36 Z1822 36),Z6006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2727 113),Z6847,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7496 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7680 u92 92),(R u65 Z66 65)⟩,⟨Z973,Z5178,Z973,Z973⟩,⟨(R u106 Z2164 106),Z6262,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3037 63),Z7048,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R (R Z4303 u22 22) u86 86),Z300,Z300⟩,⟨(R u90 Z1319 90),(R (R Z5403 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2345,Z6549,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z7146,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4783,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1542,Z5825,Z1542,Z1542⟩,⟨(R u113 Z2536 113),Z6756,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,Z7285,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),Z6038,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6884,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3689,(R Z7518 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7740,(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),Z5236,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2180 106),Z6334,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3125 63),Z7074,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z353,Z4468,Z353,Z353⟩,⟨Z1343,Z5440,Z1343,Z1343⟩,⟨(R u102 Z2383 102),Z6595,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),(R Z7176 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4836 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1648,Z5856,Z1648,Z1648⟩,⟨(R u113 Z2572 113),(R Z6796 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R Z7335 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4989 u76 76) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6103,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6905 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,(R Z7545 u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z7633 u92 92),(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5049 u76 76) u124 124),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6977 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4160,Z7793,(R u1 Z195 1)⟩,⟨Z1181,(R (R Z5324 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2230,(R Z6402 u92 92),Z2230,Z2230⟩,⟨Z3194,(R Z7109 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),Z4708,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R Z5630 u124 124),Z1447,Z1447⟩,⟨Z2454,Z6713,Z2454,Z2454⟩,⟨Z3318,(R Z7227 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z691,(R Z4896 u124 124),Z691,Z691⟩,⟨(R u36 Z1773 36),Z5968,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6829,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3595,Z7447,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7656 u92 92),(R u1 Z38 1)⟩,⟨Z951,(R (R Z5083 u22 22) u86 86),Z951,Z951⟩,⟨(R Z2108 u42 42),Z6226,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7030,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4266 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1259 u26 26),(R (R Z5365 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2261,Z6494,Z2261,Z2261⟩,⟨Z3218,Z7129,Z3218,Z3218⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4756,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1500,Z5731,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7255,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6012,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2738 113),Z6857,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R (R Z7501 u88 88) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3980,(R Z7687 u92 92),(R u65 Z70 65)⟩,⟨Z981,(R Z5192 u124 124),Z981,Z981⟩,⟨(R u106 Z2168 106),Z6278,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),(R Z7054 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4310 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1323 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2352,Z6555,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z7151,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4788 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5829,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6762,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7295 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z6054 u92 92),Z1911,Z1911⟩,⟨(R u102 Z2787 102),Z6888,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3694,(R Z7525 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z139,(R Z4076 u76 76),Z7758,Z139⟩,⟨(R Z1071 u86 86),(R Z5266 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2184 106),(R Z6350 u88 88),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4500,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1388 u92 92),(R Z5497 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2388 102),Z6616,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R Z7190 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4854,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5862 u124 124),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2577 113),(R Z6801 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3547,Z7369,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z787 79),(R Z5006 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R Z6122 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),Z6915,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3745,(R Z7557 u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7639 u92 92),(R u65 Z22 65)⟩,⟨(R u90 Z904 90),(R Z5053 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u40 Z2038 40),Z6195,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),Z6986,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4180,Z7810,(R u65 Z221 65)⟩,⟨Z1190,(R (R Z5341 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2238,Z6446,Z2238,Z2238⟩,⟨Z3198,(R Z7114 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),Z4728,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z5650 u124 124),Z1478,Z1478⟩,⟨(R Z2501 u104 104),Z6720,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3351,(R Z7232 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z702,Z4900,Z702,Z702⟩,⟨Z1809,(R Z5981 u92 92),Z1809,Z1809⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6834,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3615,Z7459,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7663 u92 92),(R u1 Z42 1)⟩,⟨Z964,(R (R Z5087 u22 22) u86 86),Z964,Z964⟩,⟨(R u106 Z2113 106),Z6234,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7039 u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z275,(R (R Z4282 u22 22) u86 86),Z275,Z275⟩,⟨(R u90 Z1265 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,⟨Z3224,Z7135,Z3224,Z3224⟩⟩,⟨⟨(R u90 Z491 90),Z4765,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1516,Z5743,Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6747,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7260,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),(R Z4933 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6022,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u113 Z2745 113),Z6872,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R (R Z7506 u88 88) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,Z7708,(R u1 Z91 1)⟩,⟨(R Z995 u52 52),(R (R Z5197 u22 22) u86 86),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u106 Z2172 106),(R Z6294 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3087,Z7062,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z334 79),Z4356,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1333 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6564,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7162,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z576,(R (R Z4795 u22 22) u86 86),Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5833 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6774,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7315 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4962 u76 76),Z758,Z758⟩,⟨(R u102 Z1957 102),Z6064,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2801 u86 86),Z6892,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3703,(R Z7530 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4100 u76 76),Z7768,(R u36 Z160 36)⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨(R u106 Z2188 106),(R Z6362 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3162 127),(R Z7086 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z380,(R Z4548 u124 124),Z380,Z380⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6667,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3271 63),(R Z7202 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4858,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5867,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6806 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,Z7390,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5010 u76 76) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1980 40),Z6131,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2859,(R Z6950 u88 88),Z2859,Z2859⟩,⟨Z3756,(R Z7563 u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R Z7646 u92 92),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5057 u22 22) u86 86),Z922,Z922⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6202,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u113 Z2956 113),Z7004,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4190 u22 22) u86 86),Z7835,(R u65 Z232 65)⟩,⟨Z1200,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1200,Z1200⟩,⟨(R u36 Z2247 36),(R Z6455 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3203,Z7119,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,Z5699,Z1482,Z1482⟩,⟨(R Z2505 u104 104),Z6729,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3373,(R Z7237 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z714,(R (R (R Z4905 u22 22) u76 76) u86 86),Z714,Z714⟩,⟨(R Z1815 u100 100),Z5991,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),Z6839,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,Z7482,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7674 u92 92),(R u65 Z62 65)⟩,⟨Z969,Z5144,Z969,Z969⟩,⟨Z2121,Z6250,Z2121,Z2121⟩,⟨Z3018,Z7043,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4298 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1273,(R (R Z5393 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2339,Z6536,Z2339,Z2339⟩,⟨Z3228,Z7140,Z3228,Z3228⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4773,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1533 90),Z5751,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2532 113),(R Z6752 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),Z6030,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),Z6877,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3668,(R (R Z7511 u88 88) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,Z7732,(R u65 Z116 65)⟩,⟨(R u116 Z1012 116),(R (R Z5205 u22 22) u86 86),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u106 Z2176 106),Z6310,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3095 u52 52),Z7067,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4448,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u102 Z2376 102),Z6582,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),Z7168,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨Z1617,(R Z5837 u124 124),Z1617,Z1617⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6791,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩,⟨⟨(R u15 Z762 15),(R Z4983 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),Z6094,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),Z6897,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3718,(R Z7537 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4114 u76 76) u124 124),Z7782,Z179⟩,⟨Z1145,(R Z5308 u124 124),Z1145,Z1145⟩,⟨Z2193,(R Z6370 u88 88),Z2193,Z2193⟩,⟨(R u127 Z3166 127),(R Z7091 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4648,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1402,Z5600,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6683,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7209 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,Z4880,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5915,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6819 u92 92),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3572,(R Z7401 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,Z6151,Z1990,Z1990⟩,⟨(R u116 Z2896 116),(R Z6957 u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3762,Z7587,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31562 ok31562)
