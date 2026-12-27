import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s27623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212048072720) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 8043708243428550230044) (lf 127005338427527) (lf 127005338427527)) (node (lf 999912930287337614) (lf 1004410480452206634) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 8117540261217354580006) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 119859854393388) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 1117024657037197352) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 828737103596027912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 990910671452045392) (lf 2056427) (lf 2056427))) (node (node (lf 79724123619464) (lf 963882483530252364) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126003273486385306) (lf 1080973873812209716) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843877) (lf 107762072190996) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 14698127515) (lf 1080973871396290576) (lf 14698127515) (lf 14698127515)) (node (lf 119310502125705) (lf 1080977167783460942) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621465800) (lf 118759201898546) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473755))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 117653515894824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618214931) (lf 1004418178778546244) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 8117450199120411656248) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217707533) (lf 1080971124630487086) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098979476296319124) (lf 1116992771199516716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278219) (lf 7969660049559096819724) (lf 51133398278219) (lf 51133398278219)) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 131952334995540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 9150666023434607001652) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 9002839851673342902292) (lf 1925315) (lf 1925315)) (lf 3506477)) (node (node (lf 85837127663780156267462668) (lf 9150666003643397701648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99740291233317385855918146) (lf 9127321608) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925325) (lf 12617121852) (lf 1925325) (lf 1925325)) (lf 3260777))) (node (node (node (lf 1105927) (lf 13086588968) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1080962874132037672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 122610311200848) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122665) (lf 1098981670956695612) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 918820095354028164) (lf 1116999922052169780) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107986675685277862) (lf 119852807913516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407790235) (lf 6936723446222775697420) (lf 138003407790235) (lf 138003407790235)) (lf 1056881)) (node (node (lf 5838921751) (lf 8043483056850111528976) (lf 5838921751) (lf 5838921751)) (node (lf 11953868503918561476612) (lf 112163608494156) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 8560235087493820203028) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 270359) (lf 109961632120860) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 14966489108) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 127556637229126) (lf 16175194287) (lf 16175194287)) (lf 3424633))) (node (node (node (lf 22541129293831) (lf 136347495235619) (lf 22541129293831) (lf 22541129293831)) (node (lf 1466419) (lf 927853678659469352) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 8560235113882099269700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892706439) (lf 963877535123947578) (lf 13892706439) (lf 13892706439)) (node (lf 16711622837) (lf 927837186387722286) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 909804095912099852) (lf 14832853197) (lf 14832853197)) (lf 3244301)) (node (node (lf 12416360585) (lf 79170474704912) (lf 12416360585) (lf 12416360585)) (node (lf 12027736550504384708614) (lf 1117012567778066522) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 127554489745446) (lf 66528037642281) (lf 66528037642281)) (lf 3408207)) (node (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 14966816828) (lf 14832738501) (lf 14832738501)) (node (lf 16175194345) (lf 134154915053656) (lf 16175194345) (lf 16175194345)) (lf 13086916643)))) (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1080949679992766492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465229) (lf 1004413779524010034) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 972870983906623530) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476770955) (lf 136352529055788) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 1116988373152940076) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 909801896888844296) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 1099005860212703312) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 1117004870861127756) (lf 5570224147) (lf 5570224147)) (node (lf 33539064504349) (lf 8043699249423435006004) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 118757188632596) (lf 942187) (lf 942187)) (lf 3522847)) (node (node (lf 14698111115) (lf 8855355968876922372112) (lf 14698111115) (lf 14698111115)) (node (lf 128106595131529) (lf 981902372551442516) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 103366441533496) (lf 7181262891) (lf 7181262891)) (lf 3440993))) (node (node (node (lf 1409359877) (lf 918823944650850332) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 109962840096808) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953375891) (lf 122608834707526) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1044936275599687736) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136196747268) (lf 837768497676632116) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339772796967) (lf 13422460972) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 97865930522636) (lf 51133398212635) (lf 51133398212635)) (lf 1056879)) (node (node (lf 10182981059645083369476) (lf 1080981571400237142) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1540280) (lf 1080973873946427446) (lf 1540280) (lf 1540280)) (node (lf 1597603) (lf 9002857866071852417044) (lf 1597603) (lf 1597603)) (lf 3162419)) (node (node (lf 121506572230805) (lf 837755296490520604) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 1004418174752014344) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876173) (lf 127555966140476) (lf 1876173) (lf 1876173)) (lf 3375473))) (node (node (node (lf 4765048839) (lf 107214597963816) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 1080963973643681832) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 1099000918718709842) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621024345) (lf 8117540273311982485564) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3154255887) (lf 927848737836482614) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 1117010363385823276) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8117369110137863028748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3219847)) (node (node (lf 1761431) (lf 810727101253877776) (lf 1761431) (lf 1761431)) (node (lf 112713432342661) (lf 113263120121934) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 9002983966861419020308) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 188431) (lf 963856087935975452) (lf 188431) (lf 188431)) (node (lf 51132727140421) (lf 1004410478975811604) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 127556905664586) (lf 16040911023) (lf 16040911023)) (lf 3539321))) (node (node (node (lf 1188972292932182022) (lf 98966985670700) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 92487031319405306755432466) (lf 1080976068271767592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003847) (lf 103363220307976) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 9003002007648207601732) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 44531361898509) (lf 1116994973108994106) (lf 44531361898509) (lf 44531361898509)) (node (lf 33539064487979) (lf 900819993112264756) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666272924) (lf 1044912086343876620) (lf 121510666272924) (lf 121510666272924)) (lf 3457297)) (node (node (lf 101165137297544) (lf 6715425569931664982032) (lf 101165137297544) (lf 101165137297544)) (node (lf 127008023060679) (lf 8855365009061525962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044840) (lf 103365502009386) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162451)) (node (node (lf 1368227) (lf 927851484870721564) (lf 1368227) (lf 1368227)) (node (lf 990904631520952460) (lf 1826896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 6936741474914936373286) (lf 7852679219) (lf 7852679219)) (lf 89619861700624)))) (node (node (node (node (lf 1138823) (lf 85764860043292) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 95660598984744) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1004411580903374904) (lf 5436465169) (lf 5436465169)) (node (lf 13724904574675183108148) (lf 846774591849726002) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476885643) (lf 837765199141748782) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 918833285130780716) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901717) (lf 990866690986868744) (lf 8120901717) (lf 8120901717)) (node (lf 2056437) (lf 9003002018643323879512) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 981897981551394894) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 8855364995867386429492) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 7231871355800711905300) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 33537050976269) (lf 8043708236831480463376) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044945627757707400) (lf 1117024657037197396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925291) (lf 12348686392) (lf 1925291) (lf 1925291)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 89620667334684) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 819754091852234792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1099000917913403462) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 9002956965054864048184) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720901) (lf 927840490224205876) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 927853678659469356) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374874) (lf 108861046964236) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2056439)) (node (node (lf 10537312389) (lf 1117024662070427760) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 1116992771199762486) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9002893894868871446548) (lf 7852564549) (lf 7852564549)) (lf 3359031)) (node (node (lf 121506572181645) (lf 85767544438812) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478226456770) (lf 1004384090159480844) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211047) (lf 115461874925636) (lf 7584211047) (lf 7584211047)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 112161125400616) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1080966172666970152) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 8117477227315245695044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 1080971125167358006) (lf 5301985295) (lf 5301985295)) (node (lf 66524279119913) (lf 7527082325669036064814) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869901) (lf 8560117989505461846028) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 14429642887) (lf 79170474672144) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 117661166649428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 1826971) (lf 7527055294175667142684) (lf 1826971) (lf 1826971)) (node (lf 12249052440094493458444) (lf 1004418175557320724) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161132323209296) (lf 14764703824) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3416479))) (node (node (node (lf 13490004103) (lf 107214866432044) (lf 13490004103) (lf 13490004103)) (node (lf 8929061901273753084066) (lf 117653516222504) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 115457848393736) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1121531563521802424) (lf 972888576092667978) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10035389073414974177288) (lf 13423370324) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001394393267) (lf 9150404814656219037748) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241853521) (lf 9002956940865608237068) (lf 6241853521) (lf 6241853521)) (lf 3227925)) (node (node (lf 118759605043336) (lf 7600869285471334072336) (lf 118759605043336) (lf 118759605043336)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 127554758180906) (lf 136904835915977) (lf 136904835915977)) (lf 3359063)) (node (node (lf 30239724216359) (lf 7600977378459460927516) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523106831) (lf 15571083368) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 7969822193439333613606) (lf 16443662547) (lf 16443662547)) (lf 810737552788455440)))) (node (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 1333122668064743432) (lf 13422133288) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7583965201) (lf 1004421476508172344) (lf 7583965201) (lf 7583965201)) (node (lf 16712114405) (lf 9002956961756329164850) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155085) (lf 107214061338670) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 981883680853491756) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711885015) (lf 81373255860236) (lf 16711885015) (lf 16711885015)) (lf 16846135485)) (node (node (lf 14161207443) (lf 117653516222499) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 1080962874132299828) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 85835946946058649289785356) (lf 981863889644453904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 1826879) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 134152767569976) (lf 16846250155) (lf 16846250155)) (lf 3342691))) (node (node (node (lf 10000375941) (lf 981891931620196380) (lf 10000375941) (lf 10000375941)) (node (lf 164930771066892) (lf 927840484519739432) (lf 164930771066892) (lf 164930771066892)) (node (lf 64327403610195) (lf 1004423676739420234) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 9002893916859104002108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 981891933230809140) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 963883575726948396) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 120955675049996) (lf 121510733373595) (lf 121510733373595)) (lf 2023647)) (node (node (lf 1237015) (lf 900805697044971536) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1080973874214862906) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 1044916484390387732) (lf 2007269) (lf 2007269)) (lf 3178809)) (node (node (lf 990895282651873428) (lf 783712100156801052) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8634058124478159274122) (lf 1004413776973873164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 134153572876356) (lf 7449731119) (lf 7449731119)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 10939433000) (lf 13355901063) (lf 13355901063)) (node (lf 1974447) (lf 13422460968) (lf 1974447) (lf 1974447)) (node (lf 64327672045589) (lf 81372987424776) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 1044942872669454404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892722831) (lf 918836589504331834) (lf 13892722831) (lf 13892722831)) (node (lf 1515703) (lf 837765193840148526) (lf 1515703) (lf 1515703)) (node (lf 6241820749) (lf 882782498147827724) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 14563860629) (lf 810727101253910544) (lf 14563860629) (lf 14563860629)) (node (lf 47834057990151) (lf 981902379933450326) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 11140726822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293515)) (node (node (lf 122056126677134) (lf 810733700471226396) (lf 122056126677134) (lf 122056126677134)) (node (lf 112713566560397) (lf 14966636582) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323209296) (lf 120960372670546) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3506559))) (node (node (node (lf 900799099506311300) (lf 113260637044780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 1080981565829988392) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 134149546344456) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255332443) (lf 8117540281008563880010) (lf 8255332443) (lf 8255332443))) (node (node (lf 79724190736521) (lf 131954818703472) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260044443) (lf 918844287226576948) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585317652275527712) (lf 91269397528596) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3391773)) (node (node (lf 6107389979) (lf 9150395787665754980368) (lf 6107389979) (lf 6107389979)) (node (lf 119310502125765) (lf 9150566957436944203852) (lf 119310502125765) (lf 119310502125765)) (node (lf 9150666052579048063176) (lf 108863597101106) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178841)) (node (node (lf 88859811084653856798556166) (lf 8855355975473992138780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758518798) (lf 1004418176765280294) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846315731) (lf 8560199068592405823526) (lf 16846315731) (lf 16846315731)) (lf 109964250185744))))) (node (node (node (node (node (lf 155655) (lf 963877532305375248) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 8855364982673246896156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998050958) (lf 1004418177033715754) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159669) (lf 6789203553321033809962) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5033517067) (lf 131952334995500) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 810743593928343596) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571222) (lf 8560117987306438590472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 1044953867785797712) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 981896882039767116) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 1117002670831239220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942181) (lf 111060607123476) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 12550627475) (lf 1117002668415320080) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147913) (lf 1117005965339295822) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 120958225186866) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 131948911886376) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026183699) (lf 1004421477313478724) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 9002893914660080746552) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 1116988376039227438) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319574676) (lf 1080966172666970156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626206978131) (lf 9002677717688710758412) (lf 67626206978131) (lf 67626206978131)) (lf 137455329837244)) (node (node (lf 1220629) (lf 131954482479188) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 837769591886659638) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 7231970434992514236436) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 85837127663781805736230924) (lf 85764860084252) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99739700883462732043010058) (lf 14966390792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974501) (lf 115461338054716) (lf 1974501) (lf 1974501)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 95668450738216) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 1116991671687872552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158341) (lf 134155384815696) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077785) (lf 7969939299124273365052) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 918820095555379332) (lf 837769597188259894) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107986675685277846) (lf 131948912214060) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675210) (lf 8117315066942334484492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 1237139) (lf 8855139796094808195088) (lf 1237139) (lf 1237139)) (node (lf 11953940561512599404548) (lf 981896882375311436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 9002956945263654748180) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 270351) (lf 918820090991181852) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 1004393986301149204) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 13556645962) (lf 16040943823) (lf 16040943823)) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 136350381572136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 112155823800360) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 93467615510536) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 9002956971651933814852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892968591) (lf 981891933633462330) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 963865983540953134) (lf 16711622837) (lf 16711622837)) (node (lf 121510733389981) (lf 7969903243938975268876) (lf 121510733389981) (lf 121510733389981)) (lf 3326221)) (node (node (lf 14563844233) (lf 1080943082922672144) (lf 14563844233) (lf 14563844233)) (node (lf 118211393167559) (lf 1117024662405972080) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 134151559610406) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440975)) (node (node (lf 319523) (lf 819740899725983772) (lf 319523) (lf 319523)) (node (lf 121509793800333) (lf 14966882372) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974505) (lf 127558113624156) (lf 1974505) (lf 1974505)) (lf 878287698908119056)))) (node (node (node (node (lf 1204357) (lf 1116999919636250640) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1116978477548601372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434573) (lf 122607492530226) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724918087124272316500) (lf 990885382684540970) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624254603) (lf 810743601377476654) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 819754091852234796) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 7748542312855034740744) (lf 5973401685) (lf 5973401685)) (node (lf 16846250203) (lf 8117540285406610391122) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 113260637093966) (lf 5570256915) (lf 5570256915)) (node (lf 33539064438813) (lf 8855355988668131672116) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 120956211920916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 14698373275) (lf 9150503874056812068880) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906121) (lf 1080981565829988436) (lf 128107668906121) (lf 128107668906121)) (node (lf 1958123) (lf 107764488110136) (lf 1958123) (lf 1958123)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 918820090991370268) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 927837185984806952) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 1004418178912763974) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1098979471933440056) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720907) (lf 878304193998700596) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855654) (lf 117661166649388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978075) (lf 101164465455116) (lf 67626206978075) (lf 67626206978075)) (lf 1007727)) (node (node (lf 83418980840616371454885892) (lf 1117010368419266646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1597507) (lf 918834385179476022) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 7748515297854340235284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 103914386186381) (lf 109961632088092) (lf 103914386186381) (lf 103914386186381)) (node (lf 113813212455051) (lf 1004421473286946824) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957100675276) (lf 134153036005436) (lf 131957100675276) (lf 131957100675276)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 102265520603176) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 109963645501480) (lf 11745419407) (lf 11745419407)) (node (lf 64327672078421) (lf 1004423677678944344) (lf 64327672078421) (lf 64327672078421)) (node (lf 66527500640313) (lf 9002983988851651575868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301739535) (lf 107214598209590) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813353) (lf 1080983764853276716) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 7231952416195958210572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227907)) (node (node (lf 12282159251) (lf 109960826781712) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878649893058) (lf 981897981886939214) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 9003001981259928535060) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 10551816850932691550222) (lf 981870486713892892) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 44535388872717) (lf 1004411578487455764) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 134153975529546) (lf 16040714415) (lf 16040714415)) (lf 3187075))) (node (node (node (lf 1188972292932182020) (lf 107214463729708) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 92487031319406406267060242) (lf 1117004865827602472) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 47834326425623) (lf 108860778528776) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 8117513257211776352326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 44531361882121) (lf 112163609141324) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 7527091336166825705524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1098955282677628940) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 118757323341960) (lf 6862999522521609830416) (lf 118757323341960) (lf 118757323341960)) (node (lf 127008023109831) (lf 9150512914241415659596) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 11409162282) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227987)) (node (node (lf 1400995) (lf 981894680399265820) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 14966997074) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 6789203551122010554406) (lf 7718199347) (lf 7718199347)) (lf 107212047745040)))) (node (node (node (node (lf 1204359) (lf 89620667007004) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 98959536521256) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 1004413779926663224) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087123332661300) (lf 9002893911361545863218) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 13624369291) (lf 109964250431534) (lf 13624369291) (lf 13624369291)) (node (lf 103915996995733) (lf 927840484519739436) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549304248486510676) (lf 1044909887320621064) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 16846332093)) (node (node (lf 12013707411) (lf 1080977171206242382) (lf 12013707411) (lf 12013707411)) (node (lf 1548475) (lf 9150512901047276126260) (lf 1548475) (lf 1548475)) (node (lf 1876163) (lf 7748380189865518874644) (lf 1876163) (lf 1876163)) (lf 3375401)) (node (node (lf 51129237020685) (lf 8855364976076177129488) (lf 51129237020685) (lf 51129237020685)) (node (lf 8560262138234951729288) (lf 9150566962934502342742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 118759604551736) (lf 16040943819) (lf 16040943819)) (lf 3162467))) (node (node (node (lf 9463472261) (lf 107212853379100) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 837768490630152232) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 122609103142986) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 9003056044246666379320) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787525) (lf 927848737702264884) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957911) (lf 112155823800364) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191309338) (lf 111060070252556) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2056431)) (node (node (lf 12147990677) (lf 702640709391581200) (lf 12147990677) (lf 12147990677)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 945837291111841812) (lf 1908965) (lf 1908965)) (lf 3424567)) (node (node (lf 121508719730837) (lf 981870486713860124) (lf 121508719730837) (lf 121508719730837)) (node (lf 8043708269824413548682) (lf 14966423564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 118760409858116) (lf 7584211023) (lf 7584211023)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 112163272884264) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1116994970222805032) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 6789032397843495747592) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643491687329514818043960) (lf 945863679390908484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956875) (lf 1116992774085738550) (lf 9731956875) (lf 9731956875)) (node (lf 11511308765289750364200) (lf 810743596075876398) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241869853) (lf 846753701128798220) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 14429905047) (lf 963849490866176016) (lf 14429905047) (lf 14429905047)) (node (lf 1026932878448541828) (lf 119860189937748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 103365233573926) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 1237135) (lf 783712102706954268) (lf 1237135) (lf 1237135)) (node (lf 12249052440094493409292) (lf 1004421474092253204) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200723048) (lf 15570108496) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359103))) (node (node (node (lf 9731907717) (lf 13423108140) (lf 9731907717) (lf 9731907717)) (node (lf 8929043885775664726162) (lf 119852807913512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 118756383326216) (lf 119311441748167) (lf 119311441748167)) (node (lf 1121531562716496056) (lf 990902974870585418) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10035389081661512728588) (lf 117661166649379) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 103916399583387) (lf 900822192135553076) (lf 103916399583387) (lf 103916399583387)) (node (lf 8657805393) (lf 8117540246923703418892) (lf 8657805393) (lf 8657805393)) (lf 3293461)) (node (node (lf 1269787) (lf 810727103401459728) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1117004865827668044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 101167015591986) (lf 136905372803301) (lf 136905372803301)) (lf 3408215)) (node (node (lf 56628003282983) (lf 918820091528314908) (lf 56628003282983) (lf 56628003282983)) (node (lf 43435743043599) (lf 16376389748) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515)) (lf 878300893047848976)))) (node (node (node (node (lf 1335435) (lf 810737553593761820) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 112155286667304) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1004410481660166204) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 8560136028093227171896) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944059559947) (lf 963877534318641198) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702859460757) (lf 1080962874132037676) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885001) (lf 7231790286609372577804) (lf 16711885001) (lf 16711885001)) (lf 2007261)) (node (node (lf 12013756563) (lf 117660831105108) (lf 12013756563) (lf 12013756563)) (node (lf 1548469) (lf 1116991671688134708) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 7231952420594004721684) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 1080943082922999824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 122609103093823) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 107764756545596) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 98961684070440) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1099000918181838922) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 972880879511273532) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 1080962877555081268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 1080977167783411756) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 127552744914956) (lf 138003407855819) (lf 138003407855819)) (lf 137455464202462)) (node (node (lf 3691175955) (lf 7526974222785304559632) (lf 3691175955) (lf 3691175955)) (node (lf 1728707) (lf 981886979388637242) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 1098959680724140052) (lf 1876165) (lf 1876165)) (lf 3359035)) (node (node (lf 990895282651873420) (lf 810733698323677212) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1679437) (lf 122604942393356) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 13288210502) (lf 16175194347) (lf 16175194347)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 117660831105064) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 119860189937704) (lf 16174669969) (lf 16174669969)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 1098986069003206724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 918841538850160698) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 918844286823923758) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 7748515293456293724172) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 12416376969) (lf 109960826814480) (lf 12416376969) (lf 12416376969)) (node (lf 12027736550504854511682) (lf 1080981571735781462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 115459861659686) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 2214830097) (lf 8043591149838238384156) (lf 2214830097) (lf 2214830097)) (node (lf 14832738507) (lf 14966669354) (lf 14832738507) (lf 14832738507)) (node (lf 1657395039200673872) (lf 134154512400466) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 107214061027363))) (node (node (node (lf 1138699) (lf 113262784528428) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 1117010363385823272) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 972892974139195472) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 927853686511222860) (lf 9731956877) (lf 9731956877)) (node (lf 846779546229620890) (lf 927851486481334324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585337443753328672) (lf 97866467393556) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3473693)) (node (node (lf 10537361555) (lf 918844284810657808) (lf 10537361555) (lf 10537361555)) (node (lf 128106595147973) (lf 9150666036628746534988) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465828) (lf 111062620389426) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145)) (node (node (lf 88859811120682653817520134) (lf 9150503880653881835548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 1004421475300212774) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 1044926379995037734) (lf 16846315699) (lf 16846315699)) (lf 918841536031588368))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981891930814890000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 963856087936303132) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998018190) (lf 1004410480989077554) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306045013) (lf 6936777505910978658346) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9597722763) (lf 131954482479148) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 95663149137964) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 7748515291257270468616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 1098997064119550032) (lf 2056379) (lf 2056379))) (node (node (lf 3422724115) (lf 1080976071694614604) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 7600977391653600460852) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 9932767252) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 14698111123) (lf 7600977371862391160848) (lf 14698111123) (lf 14698111123)) (node (lf 128107668906181) (lf 9150548944137946316878) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 127555295051826) (lf 7449960523) (lf 7449960523)) (lf 3375457))) (node (node (node (lf 1089541) (lf 109964250284060) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 136347495268392) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438002440724053245970) (lf 1099000917779185732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 972878680488017976) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000833945388945089052676) (lf 1116999921649516590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675520925844) (lf 112163608428588) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51133398278171) (lf 91268860657676) (lf 51133398278171) (lf 51133398278171)) (lf 1056891)) (node (node (lf 46732801187861) (lf 136352529055828) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 918844287360794678) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 846758099175309332) (lf 1990851) (lf 1990851)) (lf 3440943)) (node (node (lf 86322065875085) (lf 783712100156768284) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291179273090748661770) (lf 1004413776705437704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175112397) (lf 118759872987196) (lf 16175112397) (lf 16175112397)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 98966985670696) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 109963377033256) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1004421478253002834) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 8117513251714218213436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171471) (lf 109964250497078) (lf 1171471) (lf 1171471)) (node (lf 1107986675685179542) (lf 136347495596076) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191345281055680184474) (lf 7969759128750899150860) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 1237127) (lf 9150287701274697891856) (lf 1237127) (lf 1237127)) (node (lf 11953940565910645915652) (lf 1080976074177642572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8117540251321749930004) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 221207) (lf 927827290380140572) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 1004400583371014164) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 115462277578826) (lf 16040943791) (lf 16040943791)) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 95668450738220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30240126951443) (lf 963882476215304232) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587207) (lf 97865662087176) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238745) (lf 8117540277710028996676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7600842263877932630150) (lf 1080966176089964602) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2039993) (lf 981880382318870574) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 8117477196528920117260) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 14564139157) (lf 1116971880478507024) (lf 14564139157) (lf 14564139157)) (node (lf 127007486189767) (lf 927853679062138956) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040680) (lf 97867943788586) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457359)) (node (node (lf 352291) (lf 837755298235498524) (lf 352291) (lf 352291)) (node (lf 13758931085) (lf 14966898758) (lf 13758931085) (lf 13758931085)) (node (lf 1990771) (lf 134155183489116) (lf 1990771) (lf 1990771)) (lf 89619861667856)))) (node (node (node (node (lf 1335429) (lf 89620666974236) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 8855419025868775440412) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523155985) (lf 1004418177570586674) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087124272185396) (lf 8117513241818613563434) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 837768490630152236) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 945830694042075144) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 9002984000946279481426) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 113262784577614) (lf 5570453523) (lf 5570453523)) (node (lf 33538661785629) (lf 9150503893848021368884) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 3260711)) (node (node (lf 8043618171440365453450) (lf 927820693713305616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044953874296258756) (lf 1080983764853276756) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2056427) (lf 108863999754296) (lf 2056427) (lf 2056427)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 918841536836894748) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 95663149137960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 1004421477447696454) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 7969939296925250109496) (lf 16712130743) (lf 16712130743))) (node (node (lf 112709673787531) (lf 109964250480692) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 131954818023468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 103363488743436) (lf 50033349713947) (lf 50033349713947)) (lf 974959)) (node (node (lf 10537312403) (lf 1080983770423492698) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 963870381587464246) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 7969876226739257507860) (lf 7852597349) (lf 7852597349)) (lf 3277107)) (node (node (lf 121506572230797) (lf 918820090991149084) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314784459) (lf 1004423672310235144) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 111063828348996) (lf 1957999) (lf 1957999)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 13423108136) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 918836583665713192) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 1099000919121363032) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943320) (lf 9003002003250161090620) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301723147) (lf 963877534855512118) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136309) (lf 1117024657037197356) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 828739302619283468) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 14429642899) (lf 918813493921382416) (lf 14429642899) (lf 14429642899)) (node (lf 918844288368394372) (lf 1080977173689270350) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 93469628776486) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 1269911) (lf 1080949679992438812) (lf 1269911) (lf 1269911)) (node (lf 51132727140365) (lf 1004413777510744084) (lf 51132727140365) (lf 51132727140365)) (node (lf 8855513644349823500462) (lf 14093533264) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847))) (node (node (node (lf 9731907719) (lf 100066497314860) (lf 9731907719) (lf 9731907719)) (node (lf 102816619602099) (lf 113255335444520) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104419557713788998) (lf 111059801817096) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1121531563521933528) (lf 8117540278809540624454) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 44532435656717) (lf 112163609403468) (lf 44532435656717) (lf 44532435656717)) (node (lf 94905178124558541550600218) (lf 819754093865517108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 7969939272735994298380) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 118759605059732) (lf 900818891184701456) (lf 118759605059732) (lf 118759605059732)) (node (lf 118211393151111) (lf 963882476215369804) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 118758665027626) (lf 136905372803303) (lf 136905372803303)) (lf 3342675)) (node (node (lf 1466531) (lf 1080973872201596956) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 14967046232) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 6936777503711955402790) (lf 16577896691) (lf 16577896691)) (lf 783715955024183312)))) (node (node (node (node (lf 1335431) (lf 85766403620892) (lf 1335431) (lf 1335431)) (node (lf 1333096278779019272) (lf 100059182366760) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7583965261) (lf 122607895183416) (lf 7583965261) (lf 7583965261)) (node (lf 16712114419) (lf 972875381953134642) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 918841538044854318) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 98961684070444) (lf 134702322573461) (lf 134702322573461)) (node (lf 136903762043081) (lf 8117513223126915891208) (lf 136903762043081) (lf 136903762043081)) (lf 2056413)) (node (node (lf 14161191059) (lf 1080977173353726030) (lf 14161191059) (lf 14161191059)) (node (lf 12685107381) (lf 963869282075836468) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 9002758786880050085908) (lf 1876131) (lf 1876131)) (lf 3457321)) (node (node (lf 51131384569877) (lf 9150512881256066826256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044953874296258696) (lf 9150666042126304673878) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 120958627840056) (lf 16040943787) (lf 16040943787)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 10000343173) (lf 10000343173)) (node (lf 1351112876580225036) (lf 109963242799144) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51133264076883) (lf 1004418179181199434) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 7969876248729490063420) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479126669) (lf 107214463991860) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669491) (lf 1080976068271767596) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 9395896332) (lf 121510733439179) (lf 121510733439179)) (lf 2056415)) (node (node (lf 12147925125) (lf 702640709660016656) (lf 12147925125) (lf 12147925125)) (node (lf 1614019) (lf 9150666024534118629430) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 972858889278717972) (lf 16443580645) (lf 16443580645)) (lf 3473719)) (node (node (lf 846763051944411276) (lf 1080949679992406044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8634004080183119200394) (lf 1004403881369075724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 120959433146436) (lf 7584210991) (lf 7584210991)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 113260637044776) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 112163608428584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045637) (lf 630578719991365640) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445145505848) (lf 972885277557784644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 12416639157) (lf 9150395804158429397038) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294605) (lf 7969840193544191967244) (lf 51133398294605) (lf 51133398294605)) (lf 3482023)) (node (node (lf 10134659209) (lf 1080943082922639376) (lf 10134659209) (lf 10134659209)) (node (lf 1630279) (lf 131954818023508) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 1826967) (lf 900818891990007836) (lf 1826967) (lf 1826967)) (node (lf 121509793849541) (lf 1004423673115541524) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792662138960) (lf 16375513168) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3383707))) (node (node (node (lf 13490004101) (lf 13423370284) (lf 13490004101) (lf 13490004101)) (node (lf 8929061900174174208146) (lf 131948912214056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 120955406614536) (lf 135804250415315) (lf 135804250415315)) (node (lf 1121530463204868280) (lf 1098989367538090058) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10035389081661512728584) (lf 117661167542358) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816351084699) (lf 837768492375031860) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241787937) (lf 8560280119092047478796) (lf 6241787937) (lf 6241787937)) (lf 3326229)) (node (node (lf 3959660571) (lf 8043591143241168617488) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 103366038880306) (lf 136904835899593) (lf 136904835899593)) (lf 3424599)) (node (node (lf 30239321546759) (lf 7896125283639350624284) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322785372643846045710) (lf 1004400584578973734) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577880275) (lf 7748515307749944885286) (lf 16577880275) (lf 16577880275)) (lf 878301992559493136)))) (node (node (node (node (lf 1597579) (lf 878300893853155356) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 113254932512808) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 1004413780731969604) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 882806687403638840) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 24740957921293) (lf 981891932828155950) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163571348) (lf 1116991671687872556) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 136354006221000) (lf 666609716033650700) (lf 136354006221000) (lf 136354006221000)) (lf 2007229)) (node (node (lf 14161240211) (lf 119857706909780) (lf 14161240211) (lf 14161240211)) (node (lf 1548445) (lf 9150548929844295155764) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 7748461254658811691028) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 85837127663781805736280084) (lf 1116971880478834704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50032947060747) (lf 1004379691844468744) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974507) (lf 108864268189756) (lf 1974507) (lf 1974507)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 1116999920441557020) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 963869282075574312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995625029) (lf 122609640030288) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 990895278289190972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918813498284261508) (lf 1080971125033140276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968320663) (lf 1117005965339246636) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 134149814779916) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 5838659603) (lf 7600761199080276983824) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 1080966172667183162) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 7969939277134040809492) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 990895282651824268) (lf 819740897712635932) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535388921925) (lf 1004421473555382284) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 118760544075846) (lf 16175194343) (lf 16175194343)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 131952334995496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974417) (lf 131954818023464) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632900) (lf 7748299118475156291592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554745) (lf 7969939303522319876164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 927848738104918074) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 109962840408110) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 8117450174931155845132) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 14563860617) (lf 918813493921415184) (lf 14563860617) (lf 14563860617)) (node (lf 12027664488512300269574) (lf 1117010368754810966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500754985) (lf 118758396592166) (lf 66527500754985) (lf 66527500754985)) (lf 3490125)) (node (node (lf 270365) (lf 8855247889082935050268) (lf 270365) (lf 270365)) (node (lf 121509793849485) (lf 14966734898) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 120960775323736) (lf 16175194345) (lf 16175194345)) (lf 107214866432035))) (node (node (node (lf 1812045835) (lf 13086916652) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579221) (lf 1080983764853276712) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 747672310303211528) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946292525157864652858) (lf 990907372917112912) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 9731956873) (lf 112161125466188) (lf 9731956873) (lf 9731956873)) (node (lf 1126003273486450858) (lf 109963243061300) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585337443753263136) (lf 101165002326036) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3490077)) (node (node (lf 10537361547) (lf 927851484065415184) (lf 10537361547) (lf 10537361547)) (node (lf 110514274869385) (lf 963883575726997582) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 11946033202) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359067)) (node (node (lf 88859811120685952352403462) (lf 927827290783072284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813078204559) (lf 1004423674323501094) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 8560235097389424853030) (lf 16309182643) (lf 16309182643)) (lf 927831143100301328))))) (node (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 981870486714220572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 1004411580500721714) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306044981) (lf 8117414162626811232298) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10403029131) (lf 136350381572140) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286613) (lf 1080959575597105196) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 9002893888271801679880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1098999263142838352) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 1080976073842098252) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504365) (lf 918833285667848244) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 115458653700116) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 12550627467) (lf 918813494458548240) (lf 12550627467) (lf 12550627467)) (node (lf 119310502109321) (lf 9150666037728258162766) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255266891) (lf 134152364916786) (lf 8255266891) (lf 8255266891)) (lf 3408225))) (node (node (node (lf 872488965) (lf 918820090991108124) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 810743593928343592) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 1004413780866187334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 990893079265935416) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017446539126980612) (lf 819754099167117364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 113263120072748) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (lf 1056887)) (node (node (lf 10182981046450943836164) (lf 981902379597906006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548473) (lf 109963377279030) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 7969840197942238478356) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 103914386186389) (lf 810733698323644444) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233316286277107722) (lf 122604673957896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974477) (lf 120958896275516) (lf 1974477) (lf 1974477)) (lf 3285391))) (node (node (node (lf 4764917767) (lf 100066497314856) (lf 4764917767) (lf 4764917767)) (node (lf 11745452175) (lf 981884780365135912) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 1004423677276291154) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305946681) (lf 9002956967253887303740) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973575) (lf 918841538581725238) (lf 1140973575) (lf 1140973575)) (node (lf 1107986125593821334) (lf 1080981565829988396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675162) (lf 7969795157547918180364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195139)) (node (node (lf 1499287) (lf 79167790317584) (lf 1499287) (lf 1499287)) (node (lf 97926681115943859833552900) (lf 1117004871196672076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8560262109091584475156) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 221199) (lf 85767544471580) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 1004406080929234964) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 118760812511306) (lf 16040911055) (lf 16040911055)) (lf 3506553))) (node (node (node (lf 1188972292462395396) (lf 107214061027372) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 92487031301390908245950482) (lf 981896874993221672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 101164197019656) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 9002983993249698086980) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187857) (lf 1080971125435793466) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1116988373153251374) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 990868890010124300) (lf 14832738461) (lf 14832738461)) (lf 3408145)) (node (node (lf 14564139145) (lf 783705505637187600) (lf 14564139145) (lf 14564139145)) (node (lf 113812943986823) (lf 7896134317226884448332) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004648) (lf 101166478721066) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490127)) (node (node (lf 417827) (lf 918844285615964188) (lf 417827) (lf 417827)) (node (lf 14832738445) (lf 14966931530) (lf 14832738445) (lf 14832738445)) (node (lf 7852679251) (lf 134155988795496) (lf 7852679251) (lf 7852679251)) (lf 107212047712272)))) (node (node (node (node (lf 1597573) (lf 107212853018652) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 9150566931048665137180) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 1004410481391730744) (lf 7583965263) (lf 7583965263)) (node (lf 112434528969722038816768052) (lf 8117540263416377835562) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 109963242799148) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 972852292208951304) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 9003002015344788996178) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 12685107381) (lf 927840484922605620) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 972888033719779464) (lf 1117012562409111636) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925323) (lf 111063023042616) (lf 1925323) (lf 1925323)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 927848736091652124) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 1116988373152940072) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 1004423676470984774) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 8117513249515194957880) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093899) (lf 918841538447507508) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407757334) (lf 136352864600108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765561280206010400794) (lf 107761535320076) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 14093889000144529899582)) (node (node (lf 12147925139) (lf 1117012567442522202) (lf 12147925139) (lf 12147925139)) (node (lf 581699) (lf 1080963973643927606) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 8117450179329202356244) (lf 7047258181) (lf 7047258181)) (lf 3326259)) (node (node (lf 103914386137229) (lf 927827290380107804) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410282221707) (lf 1099000913752653832) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211051) (lf 13153992772) (lf 7584211051) (lf 7584211051)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 13423370280) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 102260219002920) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610181) (lf 1099000919389798492) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943288) (lf 909834882237677636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723143) (lf 1080963977066709046) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136297) (lf 900818893197967406) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 8117396131735627300876) (lf 6241869909) (lf 6241869909)) (lf 3293443)) (node (node (lf 12282159239) (lf 927820693310341136) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 1117005970708299854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 97867675353126) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 1269903) (lf 1116978477548273692) (lf 1269903) (lf 1269903)) (node (lf 51132458639373) (lf 122605479264276) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 14496235600) (lf 1974385) (lf 1974385)) (lf 3309947))) (node (node (node (lf 110510650499207) (lf 102265520603180) (lf 110510650499207) (lf 110510650499207)) (node (lf 6863008549520194945170) (lf 1080977167783411752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 9127460872) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1121531563521933496) (lf 945866977925791818) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 82209907356971112272592904) (lf 113263121031246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103916399648923) (lf 7896026217641687826484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 8117513225325939146764) (lf 1827023) (lf 1827023)) (lf 3178773)) (node (node (lf 118759605059720) (lf 7527082309176361648144) (lf 118759605059720) (lf 118759605059720)) (node (lf 8486466157489772093634) (lf 981896874993287244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404873) (lf 120957688315946) (lf 132506789404873) (lf 132506789404873)) (lf 3424597)) (node (node (lf 1368103) (lf 1117002669220626460) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 14967079004) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846332147) (lf 828753596270444582) (lf 16846332147) (lf 16846332147)) (lf 878297594512916496)))) (node (node (node (node (lf 1597575) (lf 783715955829489692) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 102258474057768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5436448785) (lf 1004418177973239864) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 990889780731052082) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 927848737299611694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 963869282075574316) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 9002956938666584981512) (lf 14564384969) (lf 14564384969)) (lf 2056381)) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 981883680853753908) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 7748434233061047418900) (lf 1925351) (lf 1925351)) (lf 3522857)) (node (node (lf 51131384569869) (lf 963849490866536464) (lf 51131384569869) (lf 51131384569869)) (node (lf 1044953874296242312) (lf 122605479125012) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16846250187) (lf 127555697705016) (lf 16846250187) (lf 16846250187)) (lf 3309923))) (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 13221568645) (lf 13221568645)) (node (lf 164929764409356) (lf 918833285130780712) (lf 164929764409356) (lf 164929764409356)) (node (lf 48933972369477) (lf 1004421477716131914) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 8117450201319434911804) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093893) (lf 963877534721294388) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 1117004865827602476) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 118756651761676) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 810733704834072708) (lf 6641530507245635469328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630403) (lf 918844287629230138) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 990873288056635412) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 990878240020267148) (lf 1116978477548240924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058123378647646346) (lf 1004410478438940684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 127556503011396) (lf 7449960495) (lf 7449960495)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 113262784528424) (lf 11208417415) (lf 11208417415)) (node (lf 1433745) (lf 113263120072744) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 8117197971152999383048) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955257345633878072) (lf 990899676335702084) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745239183) (lf 109964250529850) (lf 11745239183) (lf 11745239183)) (node (lf 12416639157) (lf 819750795330633774) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 7453367388276404027404) (lf 51133398294557) (lf 51133398294557)) (lf 3178761)) (node (node (lf 12416376981) (lf 1116971880478474256) (lf 12416376981) (lf 12416376981)) (node (lf 56630687948871) (lf 136352864600148) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 1826959) (lf 7527082315773431414812) (lf 1826959) (lf 1826959)) (node (lf 13758980293) (lf 1099000914557960212) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200723024) (lf 118761349382226) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3408255))) (node (node (node (lf 13490069641) (lf 112163272884268) (lf 13490069641) (lf 13490069641)) (node (lf 8929061901273685835922) (lf 136347495596072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 127552476479496) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 8117513259410799607882) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512712200) (lf 119860190797914) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 138001260109979) (lf 9150422829054728552500) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337443753328720) (lf 9003001976861882023948) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3375389)) (node (node (lf 6107144219) (lf 8855247882485865283600) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 9150548943038434689100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 107764085456946) (lf 136905372803273) (lf 136905372803273)) (lf 3490135)) (node (node (lf 56628540153895) (lf 8043699236229295472668) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920481182758551566) (lf 122606687223846) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880243) (lf 9002893904764476096550) (lf 16577880243) (lf 16577880243)) (lf 878304191582781456)))) (node (node (node (node (lf 1335443) (lf 878301993364799516) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 5637505064) (lf 58827026571307) (lf 58827026571307)) (node (lf 47834460741651) (lf 122608700489796) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023543) (lf 7748515317645549535288) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 1080959579020197934) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925874) (lf 1080963973643681836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 7748299120674179547148) (lf 1794139) (lf 1794139)) (lf 16443482301)) (node (node (lf 14161436819) (lf 119859854393428) (lf 14161436819) (lf 14161436819)) (node (lf 12685058205) (lf 9150566944242804670516) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 7969822183543728963604) (lf 1990891) (lf 1990891)) (lf 3457325)) (node (node (lf 85837127663781805736280076) (lf 9150548910053085855760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 1004384089891045384) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175161549) (lf 111063291478076) (lf 16175161549) (lf 16175161549)) (lf 3228009))) (node (node (node (lf 882786900221427845) (lf 10939105320) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11142328850567594852366) (lf 981883680853491752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 122610042732624) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440295513) (lf 1044938474622943292) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 918820095555379338) (lf 1116991674574110772) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 828762948696850582) (lf 117653516222508) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855771) (lf 6789149493632830849036) (lf 138003407855771) (lf 138003407855771)) (lf 1056889)) (node (node (lf 5838659591) (lf 702640712344371216) (lf 5838659591) (lf 5838659591)) (node (lf 11953940565911115702338) (lf 927853686846767180) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 270363) (lf 837755296490553372) (lf 270363) (lf 270363)) (node (lf 51132727140427) (lf 1004423672578670604) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194319) (lf 120959567364166) (lf 16175194319) (lf 16175194319)) (lf 3375481))) (node (node (node (lf 1122313) (lf 131954482479144) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 136352864600104) (lf 16107552912) (lf 16107552912)) (node (lf 102762089264516544363790356) (lf 9002677715489687502856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775456473) (lf 8117513256112264724548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745222791) (lf 107214866645050) (lf 11745222791) (lf 11745222791)) (node (lf 1515701) (lf 918829987132964910) (lf 1515701) (lf 1515701)) (node (lf 51132995575837) (lf 9002893890470824935436) (lf 51132995575837) (lf 51132995575837)) (lf 3178765)) (node (node (lf 14564139159) (lf 927820693310373904) (lf 14564139159) (lf 14564139159)) (node (lf 12027736546106338197510) (lf 1080983770759037018) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 120957419880486) (lf 66527500738601) (lf 66527500738601)) (lf 3359055)) (node (node (lf 270353) (lf 9150395794262824747036) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 14966784056) (lf 13758980237) (lf 13758980237)) (node (lf 1974511) (lf 127557845188696) (lf 1974511) (lf 1974511)) (lf 112163272884259))) (node (node (node (lf 2885787659) (lf 117660831105068) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 1117012562409111592) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 7231952413996934955016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 1098993765584617552) (lf 2056435) (lf 2056435))) (node (node (lf 9731940489) (lf 112163272949836) (lf 9731940489) (lf 9731940489)) (node (lf 1126003273486450842) (lf 963880283500363828) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1585337443484827680) (lf 103364025614356) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3522845)) (node (node (lf 12550643867) (lf 981894679593959440) (lf 12550643867) (lf 12550643867)) (node (lf 128107668906183) (lf 981897974504915022) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 115460666966066) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391835)) (node (node (lf 127005875364007) (lf 7896134290838605381660) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1004400584847409194) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 9002956955159259398182) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927848735286345744))))))
set_option maxRecDepth 524288 in
private def p27623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed619c83b4876f0ce41db4431867610c223fc4ed08fd12062768480899713ac26544c789d6131a262c4eb0989132627584c89d470ce47514f8d866e3ef2794c2dd1e5137fe24b8dfe9efb0cec7be4f6383d63d8a294c5291f193ba62768ee89e0707b47814fcf807a3b2a103c557040d3f360a48df702d51dde3c787768e671f0c39947b58f6a099a7e5c17f03693f260b08165072d3f1e30783450f771d243dd4d15820a3d42688cd111a293f16123808d04591bce37987ba9f8715542a6866e9d9f14ec7674fc18b3a168c2954fbf83123b82129c6bb04a607627dec05b0aae0dda7ddc1ed0d0a19fc13b4fb981be036c0114345865a0d127dbc51b002e3c6a794c62d1beb051c1614d2d882a3ca2689cd130872114c2278d2a9a27344c22384431a59344e69e845b1cb910be19d842e9a233444689845b1be9344622384431a2137fe0a48dfe9f6b111c72f4fb388b6111c7304fb18312034c0ec41c18d7e3eb420e877d0efe1f543e887850ee63d240e0846e9f5f14cc2bf46ff8d7e124426d8f9903ba1e440ce87410dfd3eb60bc867b1f5710742584fa98d0a0bf27bacf751b6234042208db486a300dc1a84fa789da12727d2c54d0afd3e8e2de85bb0a553e860a382be9f3f05ec0114f9d83ba136c35f8f490c9a3e6e3c487c18f861f027ccc1dd09b613ea7cbc54d0af53e56122822a9f2734c4733843b1cc53e466a58e69088a3a3a7a8c32d006204a47a88344885f17f42174dff89da18cc1b484849bef13b475c8f7f0c66121268acd151bfe11146fb442f823e10ba7c7c177083a12ba7c6c51b002e08221a9c03b06a53e2e0e681689f1310c4215814d092e12127c3c1d502d13e160e681b89f0704542184f819ef63dfe02782089efb13ac276842a9ef715542a886ba84cf079c1334f79867604542174f778d0a0bfa7bacf751a0e10f46854f7588ae11146ec4f73867610ba3d1c541008a159c03386db8f461e0c36d4f71828e0b127b7c1e90a9a08127b6c31b06513b5606483230b6a1b0420c8f110bb21c8e76a87229ed703241204f69862e139c7b24f678d0a0c027b2c17f03753d8e2cd8095045d07f60f1804303f93d8629785669ebf17242e2852a892711942494341865a0d027aec97b13ce02745524f5b879a0f2c1e08e509eb31ac43394f578292120a38dc3310b121c6c1104f55839a05aa110c1e5010608823a4c7830e913d4e0e6816e8de71e0c3794f518e961bd639f86f49d73155c75c4f4f824a06727a6c5330a9a3c727a5c6b3040209527a4c49109f53d1e2da86d49e8b16d419280c9047d3d0e2da85d69e831b0420c84fc9e7f3c7435d4f3d866e13bc27683768cc3198435d4f3b84aa023c07183b48e531f2c3944f3981b2040279bc11f08650ab619182ac9e6b00ac1a180631e671b643a24f3180560d0a797c33700aa038c1bb420783d2016c12682069e5b022c1d94f2b830205f41d94f298832103c4c24f278faa1c8a792c4fd03363c8e3c386f98fa21be2790c14902dd3c2e3118f0a9e3f3b543af4f1d8d0219fc29540c38b26173205fc0bf0012030a78dc1e9040d3c6604583b49d7307a475c4f178a6a199c2bd4f15838e03ca789c5b50bb13c462da81f10481100e27780e308053c3e04583b69e1b14cc2c785aa8f1b1e3c3c64f0b864607c42da824103920aba784c039021e008a783c14705b205ba782c67b02f20baa346c68d0b761aea781c5fd023e09ca780c5ed0a5618a430e47cd8a8a01241b046d98f9a1b6277fc039035e04da77ec04500cd3bee073825e9df31a1435d4ef78d8a1d0a77ac03301fe02f2779c5cf04bd1b3636687b90c213bc631b815305851d4e3a987cb0e853bbe008800900f13bb60aa81d887c714c4018845b068d0d4e1f183529dd7111c083812a9dd318dc0a984829dcf07740e584fb0e021f543c24ee58cb21aea771c6550e621f543df4ee18d06131a76fc65f0d751b4619c86d08f6f055c0ec46d18b3602541da46c98a5a1b6436d86c90da21edc3d1860f0a0e159a76ec335070a0d4276dc68d05f93b4604482450459043e088810f03b11ed639487cb0f691c2e768870a8807172c2014ed989de172c203434d866a0d32756c1ed052a3ab2388c4ef08051b4e36987108ea31e0c3a84ed78d5e17643e98ed58faa1ea2769c7cb0ea51d3619a83528d8b1b143a64ed18f961e6a765c3351d951d563a787548e7305240ec42d38e720b4a767c3e106a53b362b3879d8d921e72396c6cd0e591d3e364874e8eb30cd41a8471b874a1d6438d4ecb8a7a0d4a764c113026d1d6636887588e3f1c7c3d786fa8e571f2c38547198e561ef438c4ec78a86159a762c115026d3b0e07b8ec18f161ba63d786e8829f05340a880228297053c0a580229d7f05140a180229d7b1a0c0c084c69d77032407a4eb980b6082275bc5b5082a3ad636081df1d6713f436ac78b0daa1eb42eb4eb1851e044c1394eaf933a123c4cb4ead822617cc1394eab839a06ea754c14702dd3a8e0be8181076d3a860e781ba9d3f3a7c7518ea09d4f36446d0827b1af93a8e7518daa9d3f3a7c144827b1b0d3a9620e89009d4709fc6ba4ea19b123a7e6cc82831ae53a7620c897a9d37105c4c04e9980a6015c0ec4b938922122c5c94e97807204da74ac437089234fa749ce931d2a009c64c4e9598b23a4e014802d18a1) (q (ReplayFast.packedGroup 6 0x416e0ef8235019203cc37286e91e4e1e2c27e86a9047e086c10e8af720b305fc7b35057899a08d40dd903f830240fa82ac53d0c393c4e7898f40a0170314071900b0f65414e31786baa0a30e6c2dc83f6a09f17dc35d471d8b7208fa11bcf410f0e1c7411b4f9d9f3a06ea826c0c90b6a1eca578c1db046a096456a8a43153a032407986e50dd23c9c3c584fd0d5208fc3c7821b043a07c457b8af10d0a3d9c17e81d106520ad435d504b83b6027c26e8f410f161ba407981c90f4e1e243998ec30d8208d452185d70baa1ab4108821306520abc824c2d915e1411e06480f29e271e2c3d386e90f0a3c9c06485b51e261e3c10880f4a08b164411550438a7a1d6239cc4ed0e71408e0989022a08308741764ff99ff22c3281fcb1f099e2c6a81ec6830302403a7f3cfe70bad40ee0e78ee0a0733b0427f5037819208740798f45206b3c9c372503383a605a2818c67b073612ca817c14b058940b606883f8a0571a3c2654fef83ba106404e8f411fde1e2c0e386e901e540a6312814108e13fde2d98ff6a04f00e405d50258efa1bda7eec19f1fba03ca811c12d004540860e9816aa03f153480ec04f1e35406e0e9816ca0331bf439b4f159e2a067a80bc54d1e35405629d834aa02706042645011839e0402807c3a9099140361d48fec9fdf07747f7500b8b662c4a804d0051625401e03b8f38a00b077c06585b30bae1ec43c686eb0e7e13fc07a83f90912017c1aa838ea007062c34784c8a0031adc24245db8f4e17562ed86a90ba93ffe2f6861c9ff7087411f4235863a08d27fcc4d9163508d64ef8ff104693fb6201825e846b277c0ee83051fda25e41898235153a2bdc590809d02ea3fbe7a0871f9e46067a11ac3050626096454e8af715aa02740ba821d033e1c7c11a4fed9606277c0ee8077153a3fbc7f680990626097412b810115ee2c8456a80c5043a1b042da823f09fa1e343934fef93be3fec1828fef00ee138458f8b1b02ee2c747fc4ffd824605aa58ec1dd0d82103c58980d91e7202641ee819f08021be41b18787163a122c27d4ffb961a277c54e80a31fda10547fcc25d16413fde06583f69feb14d42bf4ff382ea067a7f8c4db16353fbe54e831304ae2bdc56a821d0b4208ac6b74fed83ba0c14189825d15ee2c840ba86c11fd7067c79184fc9fd31a0c2644fe79fca13fa7c9cf9300f13f963c687b0848316e41204fe38a9a3dfa7f0c0f51fbf1bb42ec4fdd8dd21bea7edc5b30ba13f661e28dae9faf1dd42374fd583a605ba7e6cf411d8203d27e3c3430e931d243834fb18f2a1e127cec181163d3e5604680950e213e4e025804d03b13e2600287069f0314cc2bd4ec388323b0c7a04f6b83961e5a3d9c0f30bae1bb637687b29e9b16fc2024f498a623f1a79dc5331f2d3cd61b184849e63032c07a4f25823e17f413a4f0b800e004c09b4ed186763e226fbc4d11d6d1f660f48fcc838318840e047d783d23e023eac1dd1e491f4e1968f348fa30ce479d47cf859e3c2a3e5c4911f391f0e0f48df68f7b344c7c947b98d7e3d223d7c4eb1f611c6e041871a8f5b07a47ca478f864a3daa3c1c1e91e991d9e1968f308e8307ac768423f864a08fa1adc32f06b50d861978360855f0c8c15741fb83c607ea0fcc1e303f109061928240847b0c9411e43a586620e92155c3230555090e192824284d7079c135426983ce09a21a1c32d06850cfe196833e868f0cb41a34425866610921aec32f06b90d7e197835e8e071d0438147178e821c5a376c7410dd9072e3c781ca8dfb1e3c37e475d8f1e1d7239fc78f0ecd1bae3c786ea8dc71cfc37146dd8e7e1b72397c73f0e5d00163c180048f4f1ebc3d647658f5e1d9238ac7af0e291dbe3e1876e8eeb1f0c3ba477f8fa21dfa3adc7d10eb51c763e8871c8f2b1f543ca46cf8faa1b3a3bec7d50ef91dc63ea87708ebf1f543af473b8faa1cea398c7d50e611e663d387b88ef71e9c3bd47578f7a1d5a370c7bd0dc11e4e3e587928d871f2c36147698f961da2357c7d70d5d1e5e3ec86ae8f2b1f4c357467d8f9e19f2285c7950a151e4e3c9850a8e131e6428547078f2e142a0e5c70703951c1638281ca8e071c240e547018e06072a367c7010395001636780048d971b2c00246c78d8e0012361c6c300093f4e01e874c85d70c8417542ed86420bb21d1c33107450e9e19883a687430cc41d044278666109a74ac4511d293f160f58fc49d9f0cd47674fbf89d63efa1a8c33506a13b862758ee09eff07a47bf4353866a0d4a7abc4ed1ead3da605a8f689f070cec7c14fd185be3db27a0c1df1e8108862c482209e97037c7a54f2b86723caa796c3391e593cde2fe8f369e1f0ce478743e3865a0f8a782c3211e093c6619c8f188f9b0cbc3e64fbd8a6e3b7275ec4e51d79101e2778406845307ac114422d83d608b2115c1eb04550d3e19a834e898713ac261434b866a0d2a1dcc33907710ece19c83b287630ce41d84eb183da3ac2200c4ef08010ffe27783fe880b13bc202442b867610aa104c1e9041108160f48204841707a4105422f83d608ba137c1ed04dd09ce0f6827288670cec219442d867610b2101c1e904050dd619b8374890f13b4243448589da1212241c4ed090509de0f6827684e307b4138427583da09d2118c1eb04610dde19b837686e70cdc1b9436f866e0dba1b8c33706e1) (ReplayFast.packedGroup 6 0x78c0fa81f71f11439e08685eb084d1cbe134872f0e11439636186ee8d9b1b343a350e38016006405e50e1802202f286fc5190a2215fa787c3df1e1d0e9e25083a6a1bb1504022856500ca104c1af50db87da0d7a3cfc7570f3d1d563aa83a4a1b317c47b94edd8a6a3b7286bc02b068a3ccc03247078ea21c1a86ac21300561d2c36e80668e031ccc38050d38a1a145c2d550d1822609da78cc58f1e31345622d8d14a19f191403740a780fe029a11bc2370acd43362c483a4a197001c3a650c98a5a0a142f490b8a18f15dc3364f0f8b1e3c3a862c53b0e99430e1be8350a18300f476750bf8a6e3f4a85ec05106e942ee1c28580a173190c229860ea16f14f41a950b587ca1d32859c3850a6e0d2a858c11f0bfa09da857c389006e0d3a7dec03b0e991bce01e8fbc825304a4379860ea15b06c474b50ab811208a2854c53b07c20d2a853c53d06a14296239837f0a960dd2851c53d21430e1c1a8509f871214dc1a84f838be23e0a84ec66f02ca19b284dc04f040525f684d8419081e25f284dc98108222d32827c5fb209d42663118263059a0aaa84bc14902d540160ef80cb200a13fa84ac0b50375424e021802b00ce42467998340a11f034c06a8022a11b05f40bd908b80e601b4011506b83be104483550898c4a050415746ad8f121e2c3e087a70caa174635685d09e1302240f58f08969f2d8c2078b4ea10f103c4f6508583ba05dc269871f8e3e13ea176c1dd05d932860ca819719413f6e2b08fdaa107054c24350818c42194283fc17b0369046608e811903b141f60dd8f6502fa08ba83dcdf5028e0a4c0b6507985be05a25c3c17f03b12e0e0bf830095ef2e0c208899c934308b42e18af6932b26544d08411170d265620c840f132941de2e580e3080941d629883430f771eec3054b0d82822c32837c08920d316441165059862e416281ec4e12079416e204841712f9412682489a1082a262a82bc17f1eed412620b841916f540fe2f9861ca06f05dc26b8f4e93bf073c7e2830085db05d433d84d305da277c0cf45838f2a41722c0c5810a1a160a78ac1db0dd61bf478a4f1383b6106436084db1e25403e36081df20d1402e0a0862503961cdc15647058e0a03ca804c0330171401e02181faa00b0fdc3b2878a9f3f098c7824f9d8f62175a7b4c11304dd38d60a98484964305242424b1386760ce42624b0d8c4a0ab21d7c3af03121322581c1db013a1eca521c18503b1277e37e873c92f307bc3c748c1807202e245fc1491e691c8e13082c28a17073c26442378f3a142a11ac79d0e8901be4ef8e350e4608d446088bf148601bc58980d90b7e10145818367046e02ac058802302f604b40dc423781b23ce40de8eab037600d40be897880df277c11b8e35046a230445f840916062c3405a81bd1d4206ec037810092f313bc20281d906ce3e7a391cb210e4625e47b48b1313be38d411b8235118222fc20a8b0d160602d479c81bd037601be01a806f20c13da620782369c6b3da44bc825d046e38d4586841516413da671a8b0d082e08da7a2c03b1d9d38d627389de963b392c693845b1c692c6e01b834c95ef166c3884a9d8d06403a4efc9df14863d1411a825d164208dc46088bf082a103c5868b03162602cc05684ef01b22a7407f8ebf03b22c6c58e8da706162bdc0c1802307be2c7e1b38400963b230445f84d3163e0f7c0c2840106ce008a58dc173046e10545868a9d081e2c4c06c80ad01662c0c46088bf099a0f742008b1b06ce2c74011830b03062bda7a2c23714860974590840f1606401c5894e07861608747034a43948625e256ac3e7017d290e3918b21046e105c804475d9d720e52391c419046f08dc7a288c1117e097412b8b2115aa16d439180b5015602c407d8b0d1d7e1b042eb87b10f1a1d745218dd109a22c7c275818103b1290e7a28237016a2c3404c84cd036206b427b83d3163607642288bce8e4708dc12e8b2104ae2b542da832514863d1411a83290d823da45868f9d0bae1ec43c684fd03861c8c8244f69846e3d1411a84e71ed206ec0be906e9ff3051c0b64ff18a1e147c30e4f45846e277c12e8b2104ae2b542da86c103ba175c3d8878d1fe213f2578c7750f1108de11b8dd11ff22bc411b8dd1207e22fc4608af11e8a415c05b80af1d7e096459086c1013225e40ef900b03b22c0c2778b1307ca40127a2caf120ae026454e897915aa416c7fc8ad51e8a169c5904f4592f22bc40ef90570132032407986e51e4e2a7411a90371e8a2bdc10d9058a0af08dc57890571ba141be57b8a9d15aa08a410e8d6a846f25e45788a9d046a133427384e5161a2c7c050905b15aa0964590906f15ee08dc34a817f04360c02825c5350c393bce2d380be95e33bcc59085df1de62c8454e897913be027457884dd2013169c5864ef3a0963bcc05f89790d820f7c1f2840320122c0a825ca9d13be25e404e904b1fe2339a825c97913be412c5868ef3153a02740ed84cd1e821e2c37480f301962c4c839c3db080541c67609046a0df3d043c2877d0cf605e48188df709662c4c8338ad4a0db1dfc3c3506b819603ca834c5b301961eca833c399080541963b8878509fd418e0a484869e2317dc31c47238b6a3c4439185d6a0c305ec0be80229f3b08d426684d11f39417e2f88f788e0b1ba438247618efe1d8282ec7a90bad))) (q (q (ReplayFast.packedGroup 6 0x44545fd84a292ff03ac4bf44a389da13ac2518c4d189210d44cb44a381322fc43218c45087e128a5fdc63b222a02645f881d709da13ac277849d02ca058c1bc810117f631245d78c431862128489d4bfb89d613bc3228c17182a304421f84a107da2dfa234cbf118762fec23486450c86304c0b28c3697f71ae484e44699876445461a843f0132075c2778469186e30cc0b1810115ed10862108bf7a22a2faa210c42117cd2f1e27684ef22091086076842117e52e9e20880cb03be40e407a4b5387da2fa2210c0ed17de10845d3843d094213ac5a980ed17de10845d3843d094213ac5e3849b171d2f1e5f88645175705945ef4ba797e230746128ba70c8a05946074ba7984a4454610843f09422e6e35c83f112a510865f780ed17e21ae43368421183a309461186430896254c2508ac1a22a30824a9c4eb171d108635c80ed0cda2fbc5f8852f005e254c89287430d8a2fcc21086450c86306456081611756084402190d701d630fa560cbf1158230dc0b08bab21da0fb461f4ac189da13bc5fd8f8d1859265e250848f1711254e22a8449189910862108c3b189a112488a84eb189213d62508b8e894b13b42759116884300bc29786b509d6115489287470f3210845c784d30c16184c50585e50bd2179c13c86a3062e3034235c11304e9108622a852f09da13ac08a84330bca182a1f8c1650cdd03b65e383f117de108488986b508d612945f5843d01d912961e3911301321ad40e884eb1842128407684db22a627da235c09907d110868898099186a30e460e83cf087a0fa40e884eb16de134c8a989f287e314f401e875922262fc41f8846b094a312c62384211882312c04c8bf103ae13b4277848b092213d46178f8d06e22ff40808bad042203ac4a944f589da1ae4277835507da0e545c281610ce510866208081066213b42778421229a30ba210cc410132075c27684eb09de3e341b88bfd02022eb40f180430422447401380eb00ca266436b84210d85129688984a5188a13ce2788c3c894b0264251843517d9128e25081d709d613bc5bf84a309e20fb42088c2d22822662251c4eb09da2e245f884ef187e11946148f8d06e22fdc5d3821114e511ae61b8469987213c461943f1813214f401e87592226075c27684ef21460de4080914f173630d461c8c33174a309c56080eb094a128c267898d132e13cc27a83ef07e211a42358f6aa29f02640eb90a3020214f401e875906f2444c2779155188e31045d6914f185d455604c81d72146040429e803d0eb20de488984ef1582128461e8ba9185603ac1f684cf13192b0604c81d109d64554560869d0376272a560c4eb09b62b028aac09903ae428c08084eb22aa027426d8998a2ab02640eb90a30202074427584ef22aa1a740dd8a0108222fa28aac1d109d625048a9c69d03752f1e889809903ae07442758bd5179a06dc5e884a1178e281c21e843517922f4c8518b9f179e04040758940978f2f540cb869d178d439e25090e6a2a317cc089829504e9444685b81d109d63f3c888514f81d60fb44c7898ca29b11941f68b7ca29701242a2835ea29317ac21250b5807614ec85a514789d613bc1f684a11401451627684eb085a3df400985191e79263e27684eb09de263c20e8990a2873e6c32a514182020dc627684ef06e144fe2078b8ca27b0f947e7437180a20df41b8513b81d60fb44c85139813207442758123032606dc2508441140d44de1e28346a26b179c366513389d244c635081b4a25f3b3c005842ca25b147c219512b89d613bc04a859b077144a61ea80ce876703ac49f40cf89d613bc1d983b10012143c3a640cd819a033c361512789da13ac8865125879e0d1a38ec0d10e3944161c09104a24714ec7e9512187b6442a88fc1dd223213f288ec4ed09de2df42088996a2371b0420c8f4122333f942ec5117822a10ca3d0c7990f41445627684eb221d444e2f88f7ca22306d4274510f822a10b2886c33b1e6d442e27584ef220f163c1d8510580a20dc2880c68f03160c0287dcf9b0ca1421e18a8f7693d3421c4f450b9846a1592805c64b041e159a775c1191ee52e8629690b88edb01240fc43a781020f1c1d3476b8a12109a074c03701d231e23abc54b06e51bc628f822e895b0fb44c640e9895a03a41dd8037004a179c22383d707c2041c6378c6d18ea02040c984a1084e1db43b586e30eae029420883a281d303a4256c037007a3162076c41b099a4412074c037007a0094004810721f6179c2238ba12202442c6368081220e4434634828d1dd61bbc37887690dc2109421384ad18de0f0458380a9014a0a94151823301d203b4164826118c6402c2c8822f04da2caa886c6a12201441e01b91010322441a885c4470bce041c2c783b7093e109c3b686f51dd6441e3508c689dd70a340c88eeaa20300dc5d184470012106c63a8193220e442c1db8ebd220227ca885cc75083631b425083c716de442634184c2a20f31d420d858d0b1e31b4882c4c309420f1c5b7510389422dba880c3cd18dd43fe2c885aaa1fb091483450fb806e31e287cc58f076943de28b8f1aa1eb166c1db410b848a3c6a03ec333021601f436150f382be0762878c181099543be18b8274a1db1504022835ea1d7150c80350e98a82159a841c149090140fe31b90829f130dbc1bb8051072d07de14a903e83eb) (ReplayFast.packedGroup 6 0x2e760678bec89eb2fac232914887670b640b643a1891e29c2093d1131841033e067812717c5033e27a80cf21460e845f4898f0946075c85a8101173a0fb460683b317712e76277898d01d62eca3b5c49b0c39033e851855b019e01ec5e0913d1739033e88990a3175214f45d6803b173a2e941cf80cf0ed52eb63a68ba5a16a0f841eb8b9d0ed72eb489c8ba48e5f29b42078a74876703ac4a843a1824e075c0e883a10e5e048c4c783b30ed62f8c8518101175e2ecc5f48ba301d61a7c0db893e8ed7049c85a8be28e5f049c2ad807b1782059460790b517690ece093911309460744091898f07662f8c5f5872f216e2f9c5f48bef03722ff48a343b383a2048c0da81d717c62f845d990a303222e8c08083b317d10e861098be321462e8a093c1270ed62fec1d084f50a5e263c0188107068a1d2c37a8be117660a1c609412797f60e84297855b176601ec016898f020e0d143a586f5024d2ebe34f8bae8ed72fec1d0852f17be05945e0898f0062041c1a2874b0dea1dac093c69f024e2ebe5d9819317dd1dae5ef8165178200c4297898f068a1d2c37a8bfb07422f643b5810700622ecc5f08baf1827064409543a187422fea5a9cbf717810e862ad81fd0062128c297898f068a1d0c3b48ed3020e0e84213c69b17dd0e862758f0f17ce12841e184270a122d4c1d04c118d7e42123b5c2910ed52ff65f7819517c12ebe5ee828117c11dae35a81d10be60ac41398271064e004c5d74649970210444cd43a789421dac1d343ef824e124c324817703ba072c36787970f0a0fbc27e43f187c20fc23dac1050bd21ed48644baf84060914180498f931e2ebc5f1845b17e52ebe5d78bfba2262faa5d7c98f088a2f8a4c7c53b131e428401b8ecf17f5263e25184ed09d62ff41a9912f131e2ea42238b9f175d263e89481d717662f9c5f58101131e2fa25fecbfd17de11045f54c0d87ae033a5fed11317de11645f94bfb97f6444c5fe8c4f08a6312a5fec459089a31325fdcbfb089a11046224bfb988e10ec6254bd580523bf25e9c12317a307540b544a389da13bc2514b9f87c20e7a385c1af11811c2601980ff00f11b4e0d884e889eb156c0fe41f982463e1a020cbc103fa01ec5f88bb317e60a9c020859120de08ec3a08bd9054e14b40b2816117da2e8c32182110086159c38581f8854f13b427784f4808313ac7878be717b616240f2852d224e2fac2f38333051e044c38486d31dfe0a3c08986b503a20c047b48275054e0ac428c8bd9008207ec1088bc2808301040248f3d17c907f65e0807b17e213ac88a8beb17663c3c89e869b17ce2f8c5f7852f078610f419f87430e561da48738bdd22a23ab45cf82b117b2150c0fe86b503a241bc34e8300978b022411641fd9d5a0ac45ec82a7047607f45e1c16117452e7e5e08ead22a201ec5d986b503aa074435c82c50d3a0c042c88740973710f41e19102972f058c1c84b8f82ce0e324cbc53b00761d62397c4eb09de0f64796463d83be3b0a076c10d0bd61cba03dc0ed2256442c1eb8bc10c7a2f6c5f4807b22422fbc5d181630c8313c45f6407ba2160f5c1dd8bf100f61b8c3a5874f17c501ee03d80a781d62fa2052c233032e02a203dd10b09d613bc2c783b900f60f5c1dd8bf109da029c0528233031e19045f48be317c20d0c4cb87430e961d145ef86c50dba1e7410990dd00ca2f940218f8d17b108d611a8f609697009c3d1499789d613bc2c783b90032002414b813693230fb48a5497f8a86010c10881f88e9f14bc1a144238c461e52076cbc101da430431e874f222a2fac5f890c10c821a6c2118bf30e8e110c2f387990c16190c3228bab17d9254e0b08bde8e9f43045f146418a5e2f8a31ec02f17c516162c8822e884716142118c35088630ea2c2d137068e0f2c61944f58a861504251cbd91f1a2f92211c3c506850fc60e884eb22650e7e34f911082071b0c211879281db02645f884ed03a213bc07683f117aa2f340db8bd70a5a040c5e4802f08aa44943a586dd09460e7c5e58f8d178e2f0c5cf80430422019a1cfcbd717aa2f2422a852d005e44943a18ed3078e020404c81d1036e12241cf83a307da2f3a1cfc74f08aa14b401791250e8e1e643a186c506622e5c27684eb0942129c5e8833b1e6e2f140f385e909ea18f432087930b0a0e7c3cb877712a611b4237804706bd254e27684ef09a627fa3a7c4ed09de150c2a08bc31f1a2f2a27ac5e90c15128e5eb8bd5179211545f886b909d62f4c336864308d311a45c7410397ae2fc435c810317a619b4321844b12a611a62698a0a8843134c4fd437189a627ba081c10317a2128404c81d709d62f3c210846917960dc45cf810112fd11a627584ef07da2d2a210cbcf0132075c27584ef06f20e1c5e58b9f020244ea081c33501020cc427684eb1e6e2f147be842d03ce146428881030026428479e8b9f17962f3c01383ed008a1b1c3a790ec87e303b404c81d709d613bc5f78421222a11a425184f507e20de41c38101132e30f46158ba907da03ac4c684cf1321265e0768bef084211a425184f507e2265c21f8b9a87e31ae41f88fa69737310c04c81d706f20e1c6188101175e263e1f680eb131d265e0768bef08d212842518b9b09eb445435c84eb0cda13d427984a1086a2e3a27ac4eb189a311421f84f489472fbc076842108d2)) (q (ReplayFast.packedGroup 6 0x3ece6f38fb31a1946ae6d88d01088e36e25a4cb55081e2d22791c1dd1e4546a62a385330af9418e831849ca34f469c6c84dfba352084c1068dfaa35338a41088deea34f31bc1068d58990338a46f7821119010fee1fd8c6e969b10245a651a594be124452c51a39ae208446a643fb9ba608446ac40c387f6030a8d0cebf02dd460e018845b1e9117f62fe9182a33f125c7904b6f89a62dba8cec49113e5466e08c842ca33334fc2218d2ea32f0fb44775195881e2cfa8c9d0b91fcb3f942ea4fe78d823f9a8c8c3e7020145361aa841b23193dde7d4914d1eed463e0e98100a31b1884236518b866e0cd41c74f6b8d7e123c7b583ee812f07340e980971d7d3fae0ef809f09ba3faa8c4cf25207d461e02481faa30b38a43218e2a9d07389474286451d0503be07784fc9efb1afc310848f1ef922fe24b88bea307047c2185181a0b625ea8bfc13302d145f61b6805ca2e345c4477428f82fe0a3c17f517b86423da28bcc54f06ed45de2f98272a2eb0364200517381aa0172599c6210c462cca89dc50d22e544be89d912ea28714cc8a151738a1e17328b8c40911d92bbe3108aee9853021c04281d8929f30a44a78409129945be2ca822c961b098c586516d89ba298a8b5c391072e125c1bb5169812207628b3c4971641456675f915900453f5e3c4841b1fad43ee24890fa9dcf123c0a08ee69f4b06940604f699f4a2ae2773c4d302ee3b9a329cf690ca5459635983e70d45458e26e87d4a2c307b41634f899f120e328afc5470af9457600a8372a2b70ddc1c75159825e05a28abc1df082213fa8aac5190a3e1732357cc4b0cf61aba8a9ca9308122a428a7c5a709d145360c3822c81db079c0764f4f82ea0c247a7514983d207b416046af8efe1aba8a3c5470af5450e2a38578a283162c2d54aa78b8e2a9a89ec609024a027c651513b86760cdc23f513983da0cec2fe852a910f221c444852aa26f0a346f05133850a3602897c14f0909195e2f8861c8ca7195c3538652a1f71afc30484d921f544a627084c89e473c8c27c5087890a421c23f4c4f811a08b23b0cc4b0ec2313a87dd0fb09ed138e0c084e30991404e2729012a24b1afc27f511d813e2702072c01900260392614c4171851445e0a0846ea20b1064882511185b619ba882c40f12bd440e35f8a80a1cb34348728de6a1d7375468282851af93c8e79184f2a1cf0c3c13b82a099d733a43228ceaa1cb0a146c250dd86260c6c13a5087829a10c236cc26d210d1b1e36c86c69fe707741858ff2a1af132426181851ee5432636084fea1731b0427b42af8e660aba857c1510415428e360911909fd427628a85130de9403e0c581830861054e0a982c481df3b04077476d8a8a1db2771cee3211138461318e10837f046c80741a38cd616020d0c1a1037e068a37fc1250dfd4216588841112ed41ee4aa840f129d414602b8208a0730b942c04751810e1d42818c05b1e35401602b90049327264c204898888f3016423c8374a01f0bbc13a4751835602e2387c70f0ea21f32802c2b704113f3e31186509f63044c1394fa58cf63ec27c7c01901713e1e08c84329efb450c27f428f851e06d23b3c02b0ecd1d5e1c180510ead3cce2088aba8ecf019479987669ed73e6c27f4f698f821eaa79ed0e502553cde85c83429e5b004411640ed866603b2775d1131dd53b467be8ed089eb133c27a40a580fe029277ec41120093b0e209900e9d7b0b5c83d41c1891e070274cc44f184d2ed62a38bb49573077455c463f89a618fa3dac2850f6938d60179124989f03448284c4b82f240c2623c4d71f1d310610890ea953b138454e4c3989d63af2617c52f0ecd30a62088a60984f14c41a24c23896a0eda60cc10f026d305e1d580dd0801305631b8e34982714d4332838b1f49303e2a385490d750a462f982910c39042e2a6810a97fb14dc8574bfb851631e25dfc1cd036d2ed62c585330a552ebe2a7837280ab01540ec43f5819610441fa4bad9a120a046c04ba981aa07625d2cf7b1d3208225cfd04f04e92e7627780d903b12d660f483370aae3c7255cc4d309f50fbe24783ee954f170c2954a438196104c2d983f88973024c25c83b693ff022411747af8f5e422c2758a4291e716cc88d46f59d7e05a2093c43b08a611440938c248c7f05dc27944f589163eb483684f889e707740cf43ef8d7e42021cfc5e904cd033e1428bdc808f0744275855b019e011c88983ef073e2ef4622807b02462e7c0db8c4b032613cc27a910b186d13d625083c713ed13ce2ad807b189644e41eb8c36873f011c88984f3073e2e7c623439f8946011c1f784f308ca0e7c1f084f317dd0e7e27681d109de0e7c7e781b709ea18fc4ff8409188113d627684ef16ce31041f684f48c7f2efc27684ef014631042048ab889eb442c61c44f389460fbc2ad84f3086a119426684ed03a213d450281b7024601ec2788bba89eb134c27a44f3a22613ca27ac4ed09d6119421a8b8887df42d4023c55b03fa2f8c06784a306aa156c5ce838d09ea449c023810717d50d861488272808f449c4c7852f00620d143a3877b0e961bd43a18047094503362078aa6808f1da4362832f054e13b42758be917322fac232849306b60d845ac88f3084a18fc066804709e219e41f744f589462e745f1898f0a5e00c41a287430ed22f74082911309e9) (ReplayFast.packedGroup 6 0x3782691d1fb02d92c7658e8e391a46113c6944e3988a2114c71c529981b6024c0ec4a7b8922122c53d52978b320bfa94ac1b3026d4a4e1e5802f06854a4631584829e330f7c78c528f9a1a4a361408d84a51700bc29785431e6d4a266cb86431b314a1e0a4862b0932120a942c1dd09a613f2922c41509ba4702892c1df224946260a3905084cf17a413f8266846b08d4617511da23a256a2cdc0950b3608b2829c06b08610ab631682ac9897123432a4781a3123bc23b2c4ed20a512ce827827687ef3a7c03741c3873619ec0bc8c4b09661e040e1876507ed04a62f38107025143de1258f1a88fb11f41bb42ef85de09da3a0c035248903de12290f70e8103c607881c301ed4a0e0e682fea0db13441cd84b389fa41b425950678eb6419c1e84ee78d7e3b9a7f5c4171fd5033e5e080cf17e53cb610282030a2e3cb2940c0991d853f9620c8fe51e8149460c0901309ca06e40dd83df24a149fe35f84fca2d308a404691689e8f16d436092110832446264bc6c1242210647a344b7896e10aa62ecc5d192d49f62fe903e9fb30e1c58d42178ac2085a6d6cdad1fb2370a6d6c3c1079636b293dd20707d134862978d20a4f3145c287857aa4ef146c289857aa4eb147428a857aa3ef07ac8fb5273982a2d740a95271a0c206d28c0c2a9146140de016819101513fd63328ff484cf150c154820f0ace1e6c395872903f6000c133502589da13bc1bd836e9c33178c2be4d19882a460268bce191a32110c68b4e1988b6111470c477f864e35d2353c4d7206e40947d646a58d4e1a9420e846f09621dce3bf87728b93172435d471f83ba1c7a1b7c54b06dd062624b8f56830b06240c2526f8b4e25f2936c2db065149ae0c5868f05fd49a61728328a4cf152c85e4f358c56125479a5257871a495c1ca52658be23d5a45fc363117e1adc1ff4185830a008a1fec1cf07fa132a931c48108fe074c35b8404a41b483429552618b1e0eda92fc3ff08021adc0e98486a0571a0c265450b87fe1004359850a8d17062c81546878d0e1a2c295525d8b7e1c4292dc0d908091d6601e8758a4b31524317852aa4af00dc3a652558bbe1aea929c03706fa479a928c08b007202f2927c23b04bd042e027810a8ef31da43bc4c238b1e308c004874ca49b00dc862524b810a022c388524986fa47f2923c3e5017d491608a8022a48700f429d83d70e994906036816ea47f0f5c78650d58086435291ec5b309b6103c88f523b893201a28c0c6c109f93e562df8f9520d1416e8c0905b08222cfa91cc62d0d7543d604a90f4a467016c9195237801a006c05e5235813e02844dd511d81424472919c55706e548c63198484a45f34041428d76a45b413c138406b8bf201aa915c62f0d7617e42434db1887e36c2914c4431bb1489e2a68208a44b17bc2f686ba86071a14181424181a20902911c6290c4e14aa910c2cb1955487e2c889fea42f0b8490b521d9f82189c30a866e88e30d54238521b8b66104c2eb521985c61602156c2dd1ee1099613282aca42f0c6419452158ae24852843c6830cfe1ac424a866d0c32421c1b48f1ca4231b0490852158aea3c72909c36320ed48460ef841909fd483e0da86a1036d483600d83b680d717d435d40698c561212000c06b000201a2905c03b241314dc3ac52078b1e0ee2902c5530d75480e6078578a4033d540db51ff87d247f629d8758a3f704c40968fb903b205f481151f98a2e08228fbc1e904a925e67938978a3eb051c0b4515d8be210aa43ac51d22b921ce4398875004547a603c804b00a210128f3c05100f10d3601e834c8ae70c6416f83288adb15cc2b68f1c808f011c5f851b58a66145c2c686610af5447e360911ea2870cdc8f44a0d89b6133c506505789b646d20e0c4cf038140c62ee9142a05b16e48164e9980563a62809c6832025054e31b815296bb155c8184333862e415a081c33302052d465a891e709162d728f9c29d0d3a0a828d4c5dd235147c62b091ef96be134c4f651ed8d421a6c15251eb9bbe083c6ae51e98a9e14aa27dc6bf09f5357e1078d5e96f30f3c1e48ccc884310845bc51e789222d465ab848f16a14796558840f1569478e0ad81d8a3c30d8c60a51df8f7a344c22884371a85477622584491cb5476e7b183e8a3b335ac1198cb4a3af00dc76751d58a760d42642c04f1909474e1e18ce0a3a3024c25e818c964747348e7830b164607c456c51cf93c607c44e951bda37a288a66dc44719b532ce65a83bd1965473665282331a9946be8e691af1a1d4736221845b1a0d472e0188d04a393022c1ef80c0a38f1b048e2c6d5217138c67188c74a387154410251c18d823aca8dfc64b14ed03360668aaca37b103c50e51938ac2464a1a3c455068d46568ca8b44a19b020c86651bb8876113474751b988a6112c21c8d3ea36f0ba44df4fbf9f7e43e28dac4cf136546ce628823318c546c629d91409ea332ec1088ca49c63378c1088d5e92172484207890a9c47376468584471bc934862988de6992f346c69084431a39321e08384451ea108361068c7718c2083c633420d990e084c1068d60990f35441088d96990b154478d4c5f80563d2262ecc5d08b611147184c5d9c46111c70f4c5b990a316c62e844318bd3216642845b088a325a642cc87088e32128d7c4451bb531a66348da90422354a8d6cd110422)))) (q (q (q (ReplayFast.packedGroup 6 0x249e48d88cd106a4b840108335001e0cec49584db124e04dc5898e5f089e3a3c14d92e31c892c4e00788cd004220d426d8927026e24ac9708335086e10e4734829b25c638da493d2e1066a0cec71748cda5c20cd419d8b1325de43bc493891b099e2334717ce951a5e23d621d8e5e919b122497792e121de23d458989271236133c94a88cd10b604cc45b82cb1c5e05848c54e2fa5c20cd419d8e2f086e388294ac2ad051e3eda877d2e1031e149401092f50266122c782929521de3ca297ac4891ff2122c94ad2e1031e14940108f0511960c5c18f88df04ea22d41319294a5df4bbc49552f3886a34aa8bac3370672103c8ba88ee844317ac11052f1839a05b23bcc49308ca04342f5877908494bbe245848f124924ae48d849112554bb62d683fea5d30cd419b92e8a5d7031495c52e98bc60e32971c30524d14b86971848f25c64b84248891aa5cf4b0c44c52e585b209ca971d2e10d424b8c245926912494b8e934892aa5c3122494152df91c21a2c4935295866e0cec6bf84651af14a0e19b833b2105465e4338f47996e08cc6b64e1983a21aea6deceb307d11c6619d8dd685d318b41604269851e2262110c10d05d209a438c8220910b4b3c48f4867866e0ce470c855b1b8e36f46e783ed10f64b0c815883d10ce1fac7a388849c3300740108017001e21cc19a8337071914a613682c1057e1ac494142d7a316144c28d82d70a5231cc70c8ddf109e235e1088d5c85af31cc46b82d72316364c42785130a360cdc19c82131b8e36f46ef857d1b9e20f48cb48d7a31622b42928021066a0ce419d8dc71bae3c1c46282731b02098c42b88d70942377496f8da5252a36cc47852958042003c94a52df975a00840078333026d4b762da85b3112a4b0c47d52db8b6a16cc48b92c311494b563588670a30f0a3c12f45458a8a461a965cd49088a3a3295fc01d0a4208b482c527789a21d82936d1c7003a0cd427380b524f5477e64687d31ca5471e27092cea0570cdc19c91749fc30ce419d902a91ef12248ef48e783be03ca420c1df0832470241ec33706724b02147c257257e210412c828f0a26148441e428f84b20a3c26692c3105e20ec20985b31d69235635e80cb082616cc2b08fe0917b0ae4104483d89ce16aa40fc81f11aa20f416c92d6903f14940108889103e49a486e8f2891130c74934485786720cec46b868b11ed210695f828f099a0964759818f003a003c05c92c310ae21ec442884111e61584172888890af076c96183390676027442b891520d64b5437386e90df21e2c7f984fd11ce4b6434582e1125a22f4186863e90af0274961926d238e215a936c09d002e146c17282d924ee08247a8863ca38f41ac7608f409d671a84194428f851e0964404428f851e1f8c0ee92c30ffe13342d986c1081e3aca878c31324d11fd63fa903f1005404e2b0911e851f4b0c3ff84cd0a4a008400e800f238e1fd4191901310161afc3118259101216cc20792170f0a1e5433b90f10fee0c440bf82ff04e6139c96b80bd051d485e35f84f7091e1fe49638802a1e30ce419d86770cf643c4402501384b213348e392170a4a008413992c30ffe0ce440485b30d82103c273833320261fec3fb81c31009471e2928021238e202c90b82db0c5a49b418882751be9471e19b833b207e200c96187ff091e096440485b3081e471a88cd11909ed4afe95f92caa5b31afc3608930a57f4afc96bc31d06514afe12c832705ca005c28d927725ae0074290800f25b206f40dc80bd039e05fc1178255257e459296cd2c3066a0cdc0b28161072625f41fd884ea5af0b6410452cb803a003c05c92caa5ab104420c8914a5a7207c81f8834a5970ce419a83e925954b466f28d8304fe3652967c33906764422966c5b31fcd4b2e289852104b216aa91ac8af103a22e4037923518214b2600e800f0179107e361813d083e11ba963c33706764b160a4849709014b0e2e583370672038c2034e659d1639942218e90a57f149428992690ae61872589c18116253c1641987b38f663c140c0891f257e200419a833907d221f447f84d10142105c67352bf8f660cd419c825d07d240d628985210b551ece04c8f0502fe237c19b8339257e20043d9825910fa226410e9035121a4b062df83fea06b41ac81a871c8f673c140e792bf10024ae40ef8099066e0ce449186c10832100448685b30f654afe289852104ba02d42d552b9866e0ce406480cb25713c1678292bd11693b660718ed8a57b04cc0dc52bb919640fc48d52b9921a3b6444c4f0584f2149428992690c3a3c1434286a29e0b09e4289852524d218744928021066e0cec46f827503723a7c0b281570902246c24782d91196098c6c0419d82ea077435f848f15721e243c287870f821cec37c8f05033a09f41429080a56f17e42154ff985ba3fe295ac5390b554ace9598d0f050633ea959c281051a361a25dc6bb0976414a958c6950d754abe2a98637217937ce0f88df2a55b0b647d0471f82ea137418580a30e3d3a1616c81529cab3954742845b1a694aae2688a3ea553134426e84d9140d4a9e2a9862b217948be9178db8a54b162c2c686ba928310644a052a3892228ea799cf3312c529be2088a6e823f047c77452a19e4a061c7764db39b66375c2228d08a53f1adc339529d8c2a1864295529b882e25da71ccddf0c8a) (ReplayFast.packedGroup 6 0x20f41dd80d106720cec0e1839b0d1613a482c84f5003a148412d822c8737102446e41c3a59e08c41cd86c7107a10341dd9171081224443c883bd258e070a3c8d2cf0d8e08c441e840912220eec8b8839b081a0ce419d8e77083a4b1c487439b89b21032118c231081a0cd419c833b1c9e39bc1cd843d1cea1a6c739439b866a0ce419d8e4f088639ba118c40d09b20eec06886d5110a0ce419d839b093e1a2c35f84f70f161ba43c88c391fc223743ea83c510ae08c43cb47d58676034461c86d50d7e221427b87870eb60cec19c868b104621c405183d28f2f41ac3fb439b8d8e20f41cd4791907a1b1a1cdc3bb01a20e6c46e879101a2237420686d50a4a00842898335001e0cec3428fd10c3a22cc3518609062e04dc7c8439b81a21494289839b11c61e5c34283130d461ece7e8861c8f2f034447183bb0f231abc274431581a21b5418286ff06291c7e35886a2862b21c418a886a881b1034363c3bb2069103606888df06760ce4345891f0776097440092c90d5e20cc04f883d121a0e6c2068ce08d5f0a3c95f41799a2e384a077c3210d7a05e2068c0d1238e03bc12e903484630074007807701824042077c0d1067630e48e386d501de20b441982310fc519ee36380668463105c4668fd1103a43ec168880e81df03448e392cf099a1b5444280ef04621afc0ee8f990f0e1be47a78fd1115d13d620b84090ffd08c636a86bf01de007406891c7001e0cec61c80bb1fc205cc36a85250042144c7e8861d026e08c43f983090dfd08c67e88885227a1c7c43540ef81a24b3c2668fe1039e07340b991c70daa23fc40092b90d7e07747f58417013e03bc18487d500be22d4091907883870cd419c833b1ca2397c1cd841d121d05e62d986ae81a31b5406881791102070c2d389028387221412e88050e060a3c44e417981a2097436a80d10386102c14784f5038200740bc867b001e02f43cb82310f211e5e36a88850a4a00842898335001e0cec182831d063613a430e81371f22182491a87f28f231afc43b87eb082e077c836883d10f508c67db801d05ce1484118833706761e5c44a890110a6087481f8791118d1e5e7db801d05ce1484118879711364b1c4494797910a087438187e70fea1e460f891cd1bd11c0e20b81df224a028483844f5803a0b9c2908231001e23fc44c887d043a097440080bd0142329a205c4cf09a223fa0e1c5a701a31b5419b833906764b640e180d1124624b40e0892908160a3c45085b924be2452205c33706760704494903f11a2188c33d84cf0642221419c8f690f2a20ec3c287b903be497c936880881a3070c96c88850816034448892c32056227464b880481a313d479385b3051e22740688ffb110113d620785b320b9108e20e911688174b642058423205613d42d9880a89eb4b6436a8337067613d438186210c464aea381c321110a3da441984e7063a1eca27ad2d90816108c27a840f0cf60c8436a88850382133c27b87850f2a188c381856110911c0e442911889eb40ac19086d5110a24340e0888f0c463da4936882e884719ec19086d5066e0ce419d88010382133c40187f50c46108c3ca8785242e103c92f87fe884716cc2da87ff25861fba205c1790cf60c8436a888503be106490887850816188427a84228817102c36a44238f2a16cc2da92e71219102e44292110f0a102c21186230f2a16cc2da890f2586226a211c88524221e2c3d384190f2e175a205c88524221e443c281df066e0cec20587970f2a187c24381390e06032406584228f2f16cc2da8423911e4b0c42d440b910a48443c286230f2a16cc2da828f066e0ce419d925f112d070e96c83210daa0cdc19d8909038623fc48392dd12061fec0e084cf0cf63d04211890083871b5419b83390676070c47d840b124624b40e0925f1251102e0e188fb2586102c33d92c325b20c8436a8885066e0ce4268841509ee1e3449292ed0f2d2496310862310b637dc3fa440b923e227440284d91d6d070e96c828f124a16cc20581c3123e201426c8eb4924b24b44508917881249da484d02b11f6242414789170b6616e44504917a5b222140e1891f125a136420491c492134b6419086d5110a0cdc19d88ff120e4b7448181c1099e103c33d89012172108e81f87850846231a0e1c4d10812070a47dd2d906421b54442890d122a244447d81c1082a133c33d888f09ee188c3c68797101716d414788968dab221436a8909101624c420a892509b242e43c587a725b624ba452cfd100dd202e12e880b23161b544848417124a136444281df09f21e2c37480a1208e2294961906b122d24be96c85d68dab24bc2d392d912624b6c88f86d4a317149428985210a36221a88fc5a71262106488f492f924a471c49784cf0b4e4b644988885242213dc88fc80b081e40ac48b50ef8832175a71bc40f259938be442828f1126325c6ecc5a711f130463fc8411083223bc41e88f8833b0c24269819c96271494010852106263ddc9728328957316d488f492b8d7e2ae2493c6bf15721e1c37c81dd09a605dc6088287033523268cb8da4911f0cdc19d88c9207e243a3fac33706761fd242dc3370676223c81f889a90930cdc19d885b207e2122466c3370676188431192d2910b1224941892709162334419888509a6249c9708337067636fc2328dd8910b249c24592e11109)) (q (ReplayFast.packedGroup 6 0x63c211889103da007c0f4800d026e0ab4446826319f50b860f682e108bb0c6c14f442383da07ac1898fa8881b364c20684370876346a206ce2d1a3a114470f440b801e4044058906087430bfc17d833b8b322f1219cc65b0d750cde0d8808b204d0cd677b8342862f12441d042d7862e06e2147c41912e508c620c841512b9079631485588387344c3de88f72595066e01b8078817702ec8138033212d026e22784391cbd00862258449086a398a00eccd31c7a064c6924017801e074c06e80e102de1d040b6400f802e003c04d849b03c9005e0cd85cf003a148400b822f230e144c0cd85cf0a4216ac44282d7066a0ce407f919707d21a846d24017910a0b5c0cd85cf003a1484147822d04be0c4c07f88c8801f003c13c82310136008419a833b002e063c09b926905ca070c34e8c5c8387026c2928021038649a486e8f29051e09e458987890e660cec94382311236237c58688ca8387070c00b819b110a07748644017802e0cdc1478818866f222404d4017802e0074290823b045a08c404d863b0a4a008493482e5103e0c7418990dd104608741318e028387066c2e783370386103c20c840b0ffd0cde19b819a88174b0c12f4337a2ea3042195c1df0832413200bc88510ce026c0108017003a003c24d887284d346b462d419b84d20cac134819b04ba1fe2134c8f90336070c404419b81ce0cdc0cd88c5081609a40cd800f002e039c03c851b04120a3c44981f118c1102e427885f06570cac04d42698136221402f82d70936213c442805f05ae026c24d80170336146c104840b04d2026c442805f05ae126c19a833b0cd219ac0b291ad11e1102e442805f05ae102c04d4269802e146c1048269109d102e24d88f887371894211435989b63d3a1abc6a107d109a62f1820c846309a404d8337109e0a3c7db82ad04610cde04d91870657126c97442698386066c4278231918a0b2c0f2cfd11159070e04d888500ee126c16b419ba52a026a09fc6b30d4504f631682c481a30c44194409b81360a3c363409b827a103404d902b24da039c8e381c301a21b544428335066e0cec46f882311c609a446e86bf1f324b1c03b87890f0a23841c887750efa18842ad846d188e1f2c1ac83ed0c0a477a09ec09b238e103406886d5110a00742908335066e0ce419d813d09ce04fc0cd87dd11c61fdc134822f0d7e133c0ef92c71cee39ac72f8e0d0f7223842c487890f0a18843ba877d08de0714258867903ca182422d88ab026634fa0cdc6af027904fe0c780d111be0c5c782413d8136471c09e813f123e134c419413f899e136c41c413d8136471c36a813d027e221435f87b91f32077c3f1413f8daa221448f892b106504f604d91c70daa04f4134819b027e08c448f880110664bac77388cb064b0b64192413f833604f4134809b238e1b5420e813f0daa1e243e083ef05920c9618983288337103406892c7064a246c20692c7100620d40bb835703be1e1c37c819b013a21fa134c09b238e103406888df11c6107496388e083cb1f043b781c30daa221419581e4827b1b54206813d0f124b1c48d883507361824134439b92361dbc442846106af0494134cfd1116d0796326846108ba150429780311f8d04f636a809b238e04f448f883903ca04fe304813e83cb026c8e3891f0f121dbc4428461024a04fe7e888b8827b04f409f8789110a1dd436a862108de09a422d86bf02721f042068335066e0e6c1ab8c4b0ab62e5c0f243578daa19141ab439b910a1c621abc40d06760d5c1c581631a810d5e1648021001e05a418acfd1026d09a636a86bf110a1dd4310846f02721f043b7840d066a0cec72e845f0246079432a8e610592090e1c5816883cb180419a83370676156c322839102ce317209fc7850efa22143c487750daa188423781c5096219e4257858708da1f0419a833b100220cc09f8e5308321044491883d121904fe3f086d50d7e18840e18885065614c419f87430e8e3b4c3c987990a820d5c3088655074a0204493413d8f0a1df444287890eea1b54310846f038a12c433c84af0b0e1afc23687c103860cac3268541027a1f8409f852f0e920cfa09fc3350676398c34d8e5e827b221436a86210f121f0435f877508da19342a087850efa11bc0e284b10cf21aac257858703923c9c3b781c30656118422e80310a5e0d0c3a1879303c60794121828f0fb5026e20681c301a21b54442801d06560cd400783390676236c47f87df04d21a2c20592c712020e6c31084f50ff6077c3dc87890eea1dbc36c846f105a13a405d81c5027a04fc72f8cef005e027404d86cb0d860c5437087431c8a0d0c81b853108c113d60e180d111b61abc27a46d98386034446d817f062e1b54310826908161afc47f88850a4a144c19d87750ede1f0421188c70db2187445786091c8e1944143846089eb10340e1807701ce1b5496389010c420e6c134840b0d7e0cec19c80d111b61a2c4428335066e20b4274892b1cd6397c64a8789008a1f4c3e085310a5e1932206c5130a42103427a879184ba16aa27ac4f5081a20946ec902b11de103c2d986d501a2215c47884d72026213a363cfd1162513d620684f5205649b227ac1c311d910360e188ed1c5e1fe21cdc1c311fe3a94134432586720cec96f42698386034419c833b11b61a2c4814231864a09a20e1c6c70462) (ReplayFast.packedGroup 6 0x49c23fec00f20c11fee00792148ff3003c843456d801e15b23fbc00f24391fd600792228fe7003c8fd47f1801e40ba3f7c00f23411bd600786f4812f003c04b47ed801e45623f5c00f154d1ebe00787ae8fd3003c5da47e7801e422a3f1c00f21191f86007908e8fbf003c81147db801e3c223dac00f1ebd1e5e0078fc08f07003c7d1477f801e1e0a2edc00f1e7d14ae0078f008a43003c78e414b801e052a219c00f1d7d053e007814e8047003c011432d801e14aa0f0c3db220d03b67e880ed003e21a416581e105c207b40f483271bd6098c189886e83c3063c0f880ed8f2e007e10f82e1064e063c11d832d04be178c290877f001a00540f4820d00f207b47d082e1003e1a7433a80ed114e234c16892891b2503b60c781e903e235846a88d5d0c960b2c037401f83d208340f68fa10a4e007c24d8497070e0e047b981e101da229c16888d2865b145428e832d01fe03f403b843302c6057412e857d0fb614840ec82e1003e145400d8523001a16ac18e83130d4206348ff83d7075212f47ba890a88670cb403b80fd031e08ec170852703da007c28a85230a3a1f7c2bf869d04ba16ac35087e10fb60c7434b86bb0b9a1f8c0b681cd02922a7485e843308020f5c2ed80ed1bc637946ee8d830f6a342a3f1c00d18311f86170852703da07a47d0851d001a1ae431c81490e7205b40d38c188fbf0b843ef85e30e911f7e17085150a3a15f43a4c69d0ce90cb6170801f0a2a07a428e800d041a178c2be857b063a126c09b8170843f0c6c17041f3a346318a0f0c2e1031e07b40f081e903d635cc6b38d511956365c6c5821f03e61a74196852f1b324a4c2f4874881db063c0f681e903d607c46a88d611a9a353c6aa8d571ab60b2c10f821d0a5e150407647dd805e0d023edc1e917be2f641078bf08fab15dc1acc62b092a19ca132c1dd06b1026e225809a827704ec132447d8aa611f225bc5f9096d0bbe08d82ee8f971a0c894479385b247d23b9c14524811b66007823b031e3ee2357c5f11dd515ce22991ba85c31b6435782e1031e07b40f481eb0ee61e4c10e8de91c0a07c413185728f271dcc36c86af031e07b40f4883f03e237b41318fd110d11dce3b986d90d5e063c0f5886d043a35a236cc1ed03d63ea442586af0ee61b62357c79305c21f2c3c982e10d5e139c84a81bd2022058496b46af8d5e1e4a3e5c0b50d5d1ef612e888281b30364388479385c21ef43c9883f060e15ce2b988448f270b8437087bd031e07a40f587cb03e21e4c0c781f103da07a42b9886904c6353a3e5c797060e15cc3b988a68f7b1b840f681eb1f52063c0f4877310de212c46181f10f2747343bfc5a7246d0cae360832a8d5f1454291879085c31abc17081e91aa61e5c3c9818e8dc3493c0c742e18dc21abc0c7821d003600343bf80b904ba0b823bfc1ed03d63ea44108cad014623642d382e183da07ac7d488e503d2354c0c7884b03e2230c3bf82e111d11abe0f681eb1f521aba3cbc77310d91b860f681eb1f521b84357cfd10d5d1e4e0f8883e8eff07b40f482db05d11dce0f681e925591c6610e884a8dc307ac6b446d9831e07a446181f11aa51b568f58d928d8f3e8442346af8d5e1b1c437830d10411b1e183830910251abe43488a90616206a22fc1492475096e36085b31fbe41aa0c7c18f08be1abc12d86c708221f9212dc51304b62154207885c8d5f117c0c786af04ae1f92357c45f031e1b54289885504b220fc357885c8dab117c0c7851310aa032c12c885d0d8216cc36a831d1b411b5641f8b0310191b1e28988548d5f3b0c0f582331ad5117e0c7825908bd19360508cb48c0b0c7c95e45219ba607a46c8820f1ab1117e0c7860508be1934357852106521b1c93492748d8f0b7c17282d90d8e1b2e2b08dd28d8f149c0f685150a461474469888700de23a41838e108d5f181422f864d064e1aba326c18f0a26106432646af831e144c0f491a700be1abc3f4887901961b040ef80f50dd61ec490d46af83da0c7418d869d0d5e1b0e6be8dd504fe3642357c18f0a26206c3f888b1013a3b0a33ccd7d1b2209f4682445f831e181428981ed03d2201c48984110cf20c9c7d088cf06360c4c45d845f11c919e6441852111ca36841838fd11175193620787fc8c0b095c0c745db8bb620dc26788308bb7134c26d891c8a4b176c3e2452183da07ac17d82fd039e1acc8fb451b9ea23142289c0e30b9647da27ac7731f5911b634186a28847149c28a876a831f07b40f4818f255a22320c7c51b031e0b94211846d1121063e2898843114613d40c782cf0a42227c93a85611c661a7470d45218846224400d800d04ba0ca443287ed08be222c18c881701720274655445f84c6117a289c4f5084622440f682df1116098c3bf44f58846224428984f51115144e16f85130a373f4444545138846224418492d7102d063e0f68601031e0c142898e9f053e222a289c51305be222a289c18f0846224427ac30710c911b6131884308bf07b41658d72831f063c40b92d7063a117c4458423112207b46ba826305b2223222fc18f102e18040f6831905be0a7a170d2750ac236a20c7c18f1146108c44881ed03d23f4444582e11f42223416682631ae50b867e8888b0846224416c888d04c607b43bf418f8c0207b4170888b031e0a1414582e51ae5063e30082e11116))) (q (q (ReplayFast.packedGroup 6 0xa345e08243004a072c5f78f451766058441f807b08720742121c02517bd075e0eb8283044b109c5f941f783962fbc88984eb17e22f0403d804717d605945d98bed216e06c45f184e9086e05841dd8ba308ce424a0ebc85117c1029e02180a700c507465d18bb303962fbc0eb84ef217e0f548128be902022f9c5f280eb0959019e41f802580ce00940e88bf1041e011a0e8c02505920744121885883a3009429a82c903962fbc35a81d503a21ae4423869f22920b0c16285f322a207dc40d832d06021994112880c87872fac23284a2804b21943d4811300ce0b4413c81cb17de2fcc1448be10366072c5f784eb09d204dc1dd8025007a44545f58bf317c60f0c221907480cf09e40e58bef09d61ecc2138865222a1ea40898beb17e6128c1448be1036621640b184e9026e2e8c1dd8025007a01145f180670886424242cc42710ca072c5f78bf305122f840d987a902260b2413c81d510b11ea63d48bdc884f072c21347b38592072c5f7885f0f661a7c432cbf305162f0242fc1cb17de0b2435c81d503de0b144238bf305121a845f0485b806a04da42cc137006a05ba428c1cb0d422fba423c1cb17de3ab434f8bdd04f62f823e6c2851a290e9e7698769074d1ece5ef8bc1050e2f823d4c27f17e51c8e2a583768c83443461546058a9a15f21dcd12d0771160e2f18f8086e30dc45b044a988ca1f321b7c4ed09de0dfc1b741fd8bce17a40fe8bea894b13b42758c09221a30d21e1c5e50bce12945f541fda24e2f720e5c4a90396160c0b383c3008e2fc423381fc8baf3f4482543c3839614d42c1866707861eca2c1c1cb07e71a7419443c383960f0c28c85a71e2d07f60fe860509d60fca254c64117d1119e1088ba287e726c42698a7285d7302460583ed180d0b6e5f8804721aa30ba0fec1cb22262fac1e181cb0c0a0fcc2208435087a0b6c175800b17c60f940fe807b204a3b7461b8c3f07da30b2175c441087a0b6c21a83c30c0a0fcc0e582eb07ca07f403d902508ce2f3c5e683ed1795119e84f81d5007a1bcc09b829902dd07f65de8bb10de607f2175c43d17c50b6e0e5869d0c0a1ad40e884ef22563c6460683011802306c5e48bb722a208cc0cb91b71809072e27684eb09de072c9038c0d003210b416d82eb189210f461242eb887e214216dc3c30b4e0b6c4238be885b718141e185a709a613bc4fe8a09081e2fa20e5c60503960b6c17583f307da119c26784db09d627aa1f9c3f309ae12a2175cc3b087e0baa254c4eb09de136c500446788ce10fc21a843d186231341bc8c2485d730d488a82ea88cf119c225845505d644546228c2b06f23082233cc49228a30c21f9c4eb09de133c50042db85b630f488a8c4305d711645e042db887e310a0e5c6050786133435a84eb0d46169c1828be70396281c50484a709520c4c4f2832109de27f42d9840f0d8213b450281d50d72175c2c187a90c42189439d8a0b13c60bac16d872283971ad426686a30786169c27684eb09de134c0ee8b8916fe211c5c686c10b660c4c59d832102ea21641f98f9d0f1a072c23384fe90b313ac2778b7f10b21ec439f8a43205a266412b8ae490b313ac2778b7f0b661b042eb48578b66103c3608ff71e3e43ba429c0cf17d5090e0ea866504863e9a302c31d0c09214622a8c20909f1e2c37488e6908713bc78c4605899a07441e181bb07ca2f8c1e184cd03a206e40dd83e5212a44541ef85a70132210c5fb843d0c0a211e27584ef227e2dfa421c4eb09de30cc60f8c3d094210f45bf8b8d1d862662302c60517cd20fe5f68bab178118162508bea878713340e8883f0c0a13ac1e18847109e033c8858842819f13b42759115224e4574067484f907e13340e890b5224606da425c0ff109300cc8708078908f2c242678b06908713ac5f58be317362f9a41fc3c309d620f641e84db16dd20f64fb84cf13e520ee28f85110b5520e696b92468787442c41c83bf0786307c8858839078e0efc85a8bba907320e460e83c9186520e661983cd216a2ee241bc043008a128a41ac00721c120c62488f98901b0b7431682ad0ce6153480e8ea88fcb10c42f8867f0d451c668e68d528e0f189488b45a585aa0ca22cfc59f0b4a0cb2370c5a10b521fd2345c09123c50bfe0fb82ad1d5904a61458128829b1c1c0a684808317062c347910105fe166c781868a803703b400d421f847e1aac820401b8036087c422401b8dc2006c07682c910621b1c16688630bc619d424d884c8037006c07682e1031e0c9c068883f0e3220d200dc01b001a02e407682e10fca20fc406809d064e32aa363c1ed03d21b1a41ac1eb1acd20ce6a28e951a5d176636085d890631a74170482f81da2162416c0ed10a12096076883e904710cc0b5482195fe122c57e405580b2015240fc09f1e290b5e0bf82d6903b3e2c0da481b83de3dec2a68046903336ac1428d74902f0384011480f839a06d4405c0ab016210ca404cb5d080648ca3c8c41903be3f32383c47f182a18bc13943d9811600ec1ec80bd0a76163c3c8435f8e0e0d7a403c51d0a9a152c02e80228f03021c7d2470f8f0248cc0a9456b83ba49122b4c6b70cdd151638785448a0315ac28085688a9f153c90244f589ea0e6a007c00f1a452016007929c8e83003c3a04803801e4832343c00f0d0d20060079258830b003c0c247ff801e) (ReplayFast.packedGroup 6 0x12fc70c43a79cf638547048e3b044239c2095c6870991041e341818c805b041c0c9802d074e1bbc09548478bc61602421c2e50ce120fe07e810a906f2c042078afa90432abc2478aaa9037061c0c180229033024c1db480d83e20b3c77147f38fc204023edc14702151f5e16e862d093619cc33885710aea20140fc85c510191f4e88085fc8f9b035c08547b7903233fa3d9d25b23d1169618785a48f530614085434d96360d340b547a18db2095202bc05700a6042a2e1c1cf1e563a8c2e184048ef714b4763476982a610ba3b3c3f10e9f06940854701a0be17c424a861c80d312140348ffe8da71b4c3808d4308aa34aa380c43d087e34c2369d1991a951aee34283130d451ae6048810a80ab18b48884025804a01522a7c0250a9d1a2e012868a8d6b009492a4339804a0ce2346c0252459198601292988c830094950460f804a4a9225dc0250975176e01290528b930094958400f804a003a2b2c0251dbd142601290f28a0b00948b444b3804a12ca277c0250b9113b6012919a89d7009491544ad804a2e7a254c0252405129601287f289470094614406b804a01aa249c0252449119e0128f92884f00948da4425804a48e21f8c02518310f0e0128eec874b00945d2436f804a2ea21aec025181d0d060128ef885d7009482742db804a2e1a162c0250fb50466012811884a7009412942a7804a3dea11ac0250fad0896012866083f300942ed41f7804a3b920f0c0250d19076601287b6821f009408741cb804a1aea085c02503b103de53d8a76819f2efc0b6407b804a01ac7c340678fea19c2031ca5714aa28a4525891714b5011e01281e90d2216847bd832c808314b430787a10acd0096067823509de0104012804700f61d5c0fc8be9079600bc0e58bef09d607840318be517da2d4c5f3834108ca02041f687430d8a3b4c1ad85050749011e0338046819f00945e04067804a2f04020816300c700940fc8b53086e2fb2023cbb303f2011c2988224808f210c0128be903f201040238bf117820a9c88a806317ce0cfc3a186c500ce128c1f6835b0786058c5f6406783f22fa40238bf1004a018c19f87450f3a1d0c362884317ce0a9c5e0804113222f945e38bed2016254a023c4ef00821d5c4218be903f2011c027806317ca2f9c19f83ed0e863b4c86680f717b5011e27780410eae2f645f2884317d207e40318be7067e3bdc4c84025844a2fa40fc8025008e0ef40fb80cf0949011e0fc85310062116c1a287431da61b142778041008e1d5c5f481cb17de13ac16d80cf180e078425282c51322019c0858bf485b73b4c36284ef0082011c3ab8be903962fbc27684eb04c2443461581e1094a0b144c8806702162fe2162cbe909da13ac25290cd05d60fb432040cf819e07e2012c1f90a620092033c0671805011e0e58bef2242011a012c025190d07f628483a4808f2f9c5f481f900622fc4031874f0e861b1402081cb17de011c4c88be5178e2fb421381f900622fc4031874f0e8e1e6401281fd1741011e0fc803117e2018c3a787470f3214bc0128047131e2fcc0fe861080c72fa40fc83bd0396018c5f7423582c601020fcc04103962fbc8eb8be283ef072c8908bee83ab1464288857c8213123c57f404180820b240ea816f1746072c5f7810917e207dc5e08b530de62f8c213802b004a110c2989135184d07de02082c903f1042602082c903aa05a45d1804104260a9c2ad81cb17de048c03d8bb31e8a10945f183bb046a0b6c3228bf280832f7c08481f717660b145f1804100f6048c1f842c583ee2ecc5d1810917be072c5f7816506ba2fc41b78be5008a0b1429884278d362fca1aec16517820cf41ae42c5858a03ac1e587d287e3072c1f88bee83ef07dc5f4442583962fbc27586d286bb00945f1852f190e2fac889912717e6033c5ee42c5979e00946438c3d2226449c62180cf181507de4218be703962fbc7a282c517e20a9c5d18be3005607dc1de852f06861d0c3a286c50e563b4c3ce835d08260fb42b2846709450d765d190ed219a128c5ed897f011208ec83442c597be04240e58bef07ce07420fbc52f054e0ef461788370e861d9c362846721b6128a0e8c5330cd6178c093d2790b5504265f68ba317be0744084812703aa05ac14c8bf2824f00940378491058904260fb8109004a2f7c0e8806f0c02049c162c02509da090e2478b1482132f7c08481d103962fbc2758bd1026613a486085a70b523f241c7854b0af5075e288857a83a318ec0eb866703a1049e0938243184a2f5c21b91151891090e093844f08722b045e441f783962fbc8608bd083a300940e58bef17e607f45e98bc1222a2fac21c8c5f17c63d140e841d783aa1ae43368ffd03ed04265ef802509da2d441718820819f14c43e640a78a960e3a03ec5190c39019e8938bfe80c744845f3404189da19ac1c2849c804b21442138bf317c2090c0eb828d17ba010442982c517c60a345e081d717ba090c033807d0e861b140318bd90a9a0ac47bf802480fb090c74c8bc280c70a34033885309de00943ab84a917c900965d18853058a2f8c0158443051a2f040eb8bdd02262e642f380cf0486009413c81cb17de13b48568bb3107e3a643a1874b0e8e1b143b486dd0ef6029c2518bd90786011424982b112322cb4212835d00fa018c31181090276032c0ef8700858b)) (q (ReplayFast.packedGroup 6 0x2fae582840f16152fa68428419081e25c25f3c2831af92f9651c840f14812c462048b1097c72c3c2078b1897c310944704bdf83f222ac1704bdd9a0a37548c18dae94172c2c20c896e8da34004505459b8da2166a5edcbd1124d064671e8ce7032234da5ecccf3032235125ebc4e503792f4e21389268c6b18d480e4bd18a2e143c2be46d1a0ee1b42018c02f006108c61188ab4979f1adc35985ff0fd5075e28c81d6979b10f47464a03930e10645b84943940610444a14a6fa0f629bc20c907a97971fac2024bc994d210644a64bc794aa2d1c2b08b44978727e42b089fa978314e430785aa910b2dcc531856116e120c67258d2708b23922407cd771a020a046cd40478b52011a014c4470051096e207825a8fff0b843ff45dd8bba22123fdc2e1101d1fe63fd87f885e317ec17843618be60d821eec6bf10610cde1ee8336977f104c7fb447d8706499a02cc05908f92ef612e801a896b12d41ea850f076e006428884309777168c2ce825d00360cb2356c6bd0d592ee635e8fda8d4f0c2435344278b16109a041ce0f1cda380474080831cf12ede5b28bb58822261a345c08d0d15216642c8d9097670a8417782a495830b843ef81b4926324c40f482be878b24347398ce7078a395a486cac11219236e22088db1cc52ec628b80111e351fc68a487f0974b27f45d283cd19952eb6402867097570b843f04ba98292282a5d2c9fd1c412e8e5d68da4829f053c24148d99f2223647da86d296ff04642ed490d96fe3d6c486479788be052424c875702dd1d962d187970a421d92469c8d303952e5e8c480570f9a3c6a42fc82110be1ac446949118fea2c0c48842f185e209c2564cb5d07212aa65548491155d2b1634181ca91af31cc46b8dde957f02d408047e78fce2e5c2458ac88fcf2afc5624135826a04bc01147db823210c20c1c1830fcd06fe3ed81bf1f41217e244885e97431f6c04987e6918b23142ac4b9f870e47525cdc1691016463a5ccc2a704092e5e2488abf891e2afa0f0c5170a3e18e40f04b89835621ba5c3c54f11f11fbe1ca87ef02d52dfe72b8f5b19b92de640d888296df0b840dd81bd006a1ff25a9ccb9046635ba016c441005926ce26884dd1365102e170840b03712cb663491b3234608cc7a84b25885e070a589c3010306214417e4b038d22072a0a5c14b0046042c08d82c695e33d1c6d24a019b5a28046574ae5879a0f246574ac1879a0efc1e48cd6955719bc336c1670cd920f6954883c954f2a9c4d684d913612a9e26d916c94f70e442a7916a93d729544f58ada941713ac918832c806300c464c46338c6615622cfc14f225e48c4317859e86d318cc1b44a05841e3552500cdad196527f65bc8e270796333a491c03907e1238e3f782c511c60dda3f7c05902920dda094c9230fdd00a601481289323367c0418d9c8eab02cc05684328107162404183ed0eaa26424f5c1f11649007e00f884c93cb10cc011810f02d917a62f48dd48b3316640e5490985ea24224f1c1eb02ae043c01e810b00ba024401144bf839a121c25f8430933345fc060499385f238624c7c5490c7125fe02e87fc92a7124c17582a2927316742d1852111d124c646282c2925f23146fa492d83a640cc1c5816c925700f48fe4929812208ba493c5330b5524964328f80924700e40b8491f8d7a195248ec0b3015a1bd248dc4930c391fb609a87ec9233164434e8066922f14cc34b84a88f0300e43c049158d6e19c208fc11f1de1230e07c80330fc602ac46149139c3a191472d49118fea19b2487c903039524361de8ce492173f0c337862d04152426085811710a1241e8348591189e1a2a060c4a30181240e2a783750c5e1e5a480c06b1ee523fe1d5871091f702744ee48f9804a0dd218bc4930c3a143431c40f7862e03da478c05704051a6634c81ca91df23bc34b823491df170411d818f11db16742d1869711d323140e542859b3235cc1428cfc91cb125c84b48e3892e05aa470c2a70411237e0e582a7118a082246ec2b903950536781814c91b7115c36948d98da6116c7c848d38eca18cc19648d19a1244cc6f0436986d21562467c8050ad123362a78f2e9167145c45948cb881e2632222c44508b633c2464c06b118f04647b944439936328c2218c9e918b18d4318832c85e708ec0c7822305e6230e219810a917b1a4c0e548bb830a132245cc4771f1922de117851f04ed22d669688b48b2f165c0e548b5882e264a459c51f0c7122c632e81ca915f0bac75848ad85e602442c248ab8d2e072a454c6630395229e3fa866e9147028c050893891430564085489f99d63332133c6450a5a099a44ec6a30d62226e2ac8520874302241d082289133024c87c48978aaa22f244ac1cf0371224e358866e835b06b4085428f851e2c6242cc8591a0922463fa81f8911f00ec1f280bc911b14bc79b488b82b6128a443c15b021522168aa87e8910705740854881851636aa19ac335132121fe25180bc90fb0a9c105487b8b7a1fda43cc6730cea14e43fa48779976191465e48738ffa042a438c113004521be07d810a90db122c3dc8af1231921ae0e781d3024121a6219816c90cf061426348658d2e0d7242fcb2110411a1e34384c290b30a2c6ea4109821201ba429c093011e0f0a406c6231019214617582728aff3dc415685490afd17862f0915e8ddf) (ReplayFast.packedGroup 6 0x26e0358f788043008404d4ce19b6236e2656cde5245236d25e6cb1709a22c1a010c021179a11546564bcd80422f347334b0989b2133c5844cdf8292120e65f84828bf344042fe85f88137399404d8e69086e3a3a2fcc2fd05f617e480745d58ac2175266ed01111e11ab62b086ac96ff2d7410288f1238615540e681cf16fe121a66dceb104e6050c0b54cd9823a474266bcc791bce08446b1443d88aa10f46ed4cd398f20a0c63246538eb60f4a2e9c6530ba5333e13891550d1933366eb8d6d1b8e08846c04ccb8c8632ea664c02f19692f9e5f38dd4998736946f082831b0132fe35886b711a520662c78818996741dc75c822a995f08ac75c8ed8995b10fc72e47d38fa642c2653c54f0659282e6538a0a98ff31fc6d04ca7882a4a6a5eecda117ba31fe6ea828d1a09314e7f18eb9071930d662882131975289e3ef8168820f08141538685020d21ee28685170a3211ac4974107840a080c47882a70022004c08346318426378a0f2c25d003618c42f1887b0fee168c2ce81e5193e229a318d2d70c6111165138a368887110c2228cdb19bd2aee0e78b868c63314c55d85e304ba0ca47e883130b4e083431883a513fe2a9c2ef86a10d3a1a3463f46319f423dc43188c350f25314e55d85e3065208342d386a118a51d263a48a18957709747794aa1829213aa35ccabb1fe9023604686b89517002c7c743a5874a2a8403782cf15152cc616882cb166102be05b80af0865328e0ac88c189462302256c1130959228e4518f5c805319142968028993711dc61f48a39146447225dc4750975320e349833890f7097400d887a98ff33246618cf504ce33da629c9fd18a52ec649a8411138927fe5d889ad013a25320a8c15101c245f22ccc59913fd31ee04783b698a709742e78c9b18a62532513c06f12921c0c5134c539906314c0758c7f251631ea629cc53199600ac6518cbe9907320c0758cd09947150c668888d1995327e24986910a9e2eea4d2c9a5043a26a264dcc811c5238746f7928b1999318e35f8ba6987b2ac4208895c945713e476088e720d603245154c1f80de123451e4b858e9a002c2ed4b7d80d610aa4cfc99f1d5d291614f90d1054924fe208893f0922122c5c2499f8922122c4cf493f95ee10442478b7c848701bc24882429233004c61e47eb8fd6028c050893e8fd727cc04e89868e93252c04e89aa8da32fe4139408b8292234c36886b724ca450a02cd2d70652022c3a481711e423c1c0458fd500b23f4407b83f1007a0e5c52f8a45146a0b346c94773807a0fc218bc31703951c8e3048f6a81b3052460a92310411022e63185e3011605c4391816f1e7200e450a91c901b20ca434e89148117022c2f18c631faa0404391c5331faa006c12f8f0724d205bc34e8919028a245491382548117022c3f583288117022c3b9816f02921c8c85a838e9073134c533408b98c6006c41c926901161faa50ac1af05c2202a423ca650916298a3a9c1eb03f10e965128a15059a284a02cc7531ea63c1c02c8f59074a083202cc0590ea649a43f5c5e32352307a3a9cf531e0e05bc3a988f120a209342aa875d91560ca23a9c20d00b2211a094c7532199025e2ab8394811715d40b781451e0e489c2b8857724d2050c0e98f2102e20b1409481af012e097c04586270ce20a6c74b4097835e050c0e982551d2e0a6c48a40598eba05c40b78059007a326c2ba857701da49a491f8919216a025a045c08b0fd6456a02ccc9b0aea05bc0a28f07244e15dc076926903a61a7448c89150ce2095460c862704be163c3f58059071d089e113825495430b441658aa09937318c3aecf070eb9325e0e5835d0b99318e2f18c5e8487090c0374c5f924a0ca2626c40501c2405a625c1af017d31268348af0988f43fc8a082549763028c05089328457172c11545a594aa105c4a5422b81c60952114c245188616941158bb104513116323864b1bcd310e1228f2c987f072c2a78638987b00440c6805698770c3c12b90aa986f41dc12f40a7814e3e023b4c7692161184e0f589188c1b2fe413b45038c26140c3064c0987323022521d21b1e3e290a61ac11321b930ce96b80be986349e44934c2d849245ba131c68d03e2098c6f547eb8fd603623aec75d041907e632c81f8985709744b644819dd23ae423f84810aaa4142614c5350cb2457c5814c25a4e6080c5ae820502a248c2610c09d0c7d307e299857d183b15244554ba597f209d24fecba513fa387247ac7eb07fd20ce74a8833089a4bca419ce9511ea20ca605cf6308052fbe7dd86a28a8b11942a249919ad226446a9490da35e46aa1e2c90d078a302c5f74c1b8872114c68347c5842e158438a87c5123d17a62f48d7c983314cc2b88890982314ec92b4c019cfa382c73982211c2d200e2c9880306ca30023dbd2b30f6d303e34888e8981b172c8bc4c0b879e474a604c177095d301e0e681b4980b100c7c64abb8d260d7246dc1ab021523662048aba86d30da429045598b7a1562369c8d90da6116446d4c0394322abc2b08aac9803164c1d84b7f8dde2dfa5ffd17717f3046c08b810a97ef01bc51a856116012fd62c983b68b2f455424945938b26165a5f9cb2511a12fc678b869106b912de25b812097df33641e38e4e96d334b44c4841116d129a620b841512a929865308a69082625325f6d28d1b51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cd253dc6bd1485278e951806e93530c3418389a893bb183c40b498da03a21ec84d456f80e2208a1b2c56f06c925861bc84008443088466a49378812105c4c644479c96390c2238d269243083c6e949059b2231bc1098dd290f318c463a486b84aa21ac3d048338bc621e2047c08f179508866638cc519da088467141218ffa0482146c20f0519171e244883286d7038458f42278b8e0daa06dc0db044d21c60f6887091ff006c12e890491c7006c12e89208f7b1ef400d485d8036097442e437391c60dca3b3c16113c51ab60ed8fdc86bf0cbc1af44bf8d6212fa26fc0390ecd009624b848901de00941f383e507be097c2018329059205940af816705be0b645eb86ad151610b463f8da100de23fc21584df03ae34fa47fc6bb08a11ab61ef840307ca0f9c00d80b7037223fc0e787fd03022fa4276805d0da60dfc6954025891203bc01283e106f20f5c09f83ff06520b240b282df037a10b463f801d00de269c4ee89370d5a4492216ca0d0c9224f44ca8be90c120c340928d28804b125c24483290592059416f82d9004a04fc0de871f0d762b145be868d0da61edc1478a3b09be01ba012c32905be0b640b3816504be125c24480ef099a0f6c273869509c2100c5eb8a3114f60e440088013004a10b40c68961199a0bd43db8be9121a34ae2158a3a999b22045968a6e92c328344b08c7f199923fe00d8c7f0f6e3c0c36986490b96038c5fc88fe99ef134c53f4caf9eca06ec0be858491972bc45068dce8c93192420c88ca96a7172c47fcb5311fd326e3cc8502966b2bc459a4c0585123ec474f4bd79e7630125a9c367193928368828f3292872d4c6d3493d9286106449e89429283283426d84cf12811f4e3e9859122712c3e1068a6e942f0c2450b49738ffa06ea4b0c9cf157a259456681db259906462d0813f06d1007600e819081df3f4407747ef813e258227bc5911eee4112221c09f143510ae6958390846308c420b841512c5091e34a8c9b0b9103be0778c3122463f2419440ef81de10ac123832905b2110c12f4451934e284c1858a32888730c486984430a7616ac87f874d0b1e32bc03a87ee8887282c0378c311b9e36bc698824308a2484c54a897316321fac7618b0e848f20ec3db828905b2097c08d82470da110ae07790d31076122424b8bd700de282c194825f05920b6431c860f0b5614ec22184df121a10ac463824f1589137e4ec8b1903ba1afc67b4443817e269c5098a37129228ec4ff84df0d7e13dc22180c5118d2f5e869883b0f6e0a24696815f05b218e45eb4d3f9ee61b4a66bc88107f6284a666ca1323262a6a5ebc25f0b96038c66b4bcd8b22411462786d11eed046e139827102363d9a584c09d152125fe05089368e072c245e640ef81de20d486990b518621c0c199921f25ae0b6447b825f041208ac8b548f782b601d443f4703a16a20d4871883b04e609d40a390590d0a0b6c43f906f01c601d453d42518f6e0a24139827505660ad482c817f05b641bc0dc82510b9110c6381897281df03bc8918c311f924b5a077ccf1180e0b6c0da817d0b0a41fc41d827517ae06f42188819099a097c3db92d700de282c16c8caf01de23dc29d874d0b56311c00391f891ef220454a8a9b152623dc6664881996a35ac1198da08e072c1c3818ad28ef73a84755897f03750a36322877a85130a34144888119fd0a2614482871a1d0a366c48d99051a33f269dc07100452b26564820c9a6f3a0c8c286470c963a22507c4dd09a2283a60fc8b510b1244e4898e5889ab307c26a4d3597f209ba684cda5226e3422669ccd318d1323662a80e9191934ce7978f8d04a934c669a8d3b0c8634e2697cbe704860e9a589c58d1db62c4c15a860e99cb33945804d1b9a36116421f8d329a5b22d463f4d2b9d720fea692c04f0335348e71d8e3f0c863902690c43b08a6391a00ec1950039347668d8e7d088e34da68dcd3b1cfe11047434d179a8a3a442238e8a9a2b03b44264d13959e28d40f88ae89a1734846dc852d1b6d340608e8022993b037420248ff8046037447f4b578aa63c42577cb550ac22d5a4bac69511a6153c7c449718c462bba141cd7f0506376a171c2e31d2d20064008b2092d709bc2fd8300832b06540cb8c9c8bbb17742e449698c4243ea077c96912e225ac4bb896f01de25d2675c937083227721b2c3650721213e67584151d3513de42784f686d30da446946518d7e194258ecb1d0f6e2bf2602cc05072133de35684fe89d7146485784ea99eb2dcc2478b6c969b465420a8b4c99e71f7c4114b698b2e187245ac8b516d133c60e781b499df023c87c4ce185660ad466bc2f71c32042a292c6bd0ac2149432740ef8c4603ba669ccd70506334c6a782111b092f261408d0494d329a45e4481799c2072a06ec0dd102d33ae74e8b44879f36bc1e78cb4999b077c966446b98fe11ac5f34b95880a03749304b8397f212ca59acccd1b4924f6207893c96672ccc59a8625172918ce7df910686d70dac3194b1594762c545698b1917062bb2672c41912d91eee61385310f752f9e5f38da0835306a40854c4198b63ecc6208d1099c30a9c2e64cad8a9217225c1c6bd1019029e0538396840f3ae410388e894630d747c044f58bf62e0a17bc10b05ee2e921b4c6b306d113565188a37146628f451f84d509e910f6656843d19c1) (ReplayFast.packedGroup 6 0x67651d8a71149e29dc4d8819d14e5046612b832701f6097485a83911d7204642fc883b118e1b443db8fa9121a2f5c57a8a3b13b20c2c634411987223ae42fb87b71f5207cc228842b17c6243408c86dc83e731a45f28da081870b7c16c82e5064e0e940af886f01f6097424e825716fe0b840b98165059212240f986010a721a6c148807d0c3a3ea42f685f10926418c2d680c30d0e15ac2288e3106e247bc35f91f10ba515ae63486fe83e712242b58c6903e617342fc883b0da21edc7d48acf151e0874579456b944215ac2fcc3df22ca1c4226ac4d51475149e24b8527105e108c46386d689d707a402d802288a311444d48a171345052e8b9814a897f2d748e18b9909d612fa2eec53d0eb117364658a35106e0fea1d2c3a50202035c79c85dd04ba14cc2628f81228e307419444c58a66197c30784c50a8e22ac93444c58b9a2f7a1d2c10101ae034c834810101ae035406985dd231e05a479c90110bf2125c7e884c50a7600f41d288710e4513161c8916b22f2154c3ae43a5a31e05a410684970936040406a80d32486430401e8871057e0404069918f02d2035443880d71e72404412e8b111d8a0e9426286bb0fda1cbc5f2905725a11fb66e887ed1476136c4d347ed9ad636444d28cf709a60b3452345f98bba040406b80d51e72122412e85f9093a21e4485870f841a28822fcc5dd231e05a408080d701aa034c79c9011091209744988a2101da08343f688f1172e3bc481f870f0a32044c86e85f8944326ac52e8a5703ba38da498cbaf08ee1d72391c8f1172e145c49843a5943e268c5128a21142646f41d281dd0e452ae612e8580950744ec8af4a5f81260ed24c7c6650b0121e634e9268902f21e46ca44c189820eda3d2c6971156093440b415382a60ab424e46ff946a296452f86ff13551b76463915512011b5e134800080fb143403e41798d06435a000cd1118ba316c7d980010dae1b7439587a518820a3415481788bbb0b7c2ee48b781222fe417a88b68bbb2bac34d8aeb064e095c16c815f0bba14140c584e90d2a16844ef91908bbb2bac193825705ca0b640b2825d20223ce44788f67199e1edc26682e114f622045f28837165a125c0eb898f0bb929ee53d806f13762a6c5418a130ac22ae2575c25705ca2bac588c25d0a723ce45b44aeb84ae0b6466e825715d60404069906895d70c9c17282d902ca09740808f3901a604fc5498b110f6e20dc4018aeb092e42ec0eb898f158a49ea588c13f0d761a32575cbe517c62cb471884db13752a4e440801d18fe26ea46ec24d11b91bc604882f50de22e9253dca93081e2a6a515c5f3023517de5fc8a2a8b2f165c82a4063969a0fec031414ba2c2052a0dfc2d91f423dc42fb81bf0651232e53d88cb07f52a460378bf715d22bfc51a8acf02121afc4064a7b94320c344d5484d9f16097412b88f1041a15ac426891c94571b448aa8850941f03f444149e98d420f122b5c56b14a9278e14590ce92eb083c3228d628ad728a44d5856b14b925ae34b84c28d8f03b436348f7a51e36a246cca91146e2b4457581f10e3123360cb89ba8d9b147c61f4015802a0dd21dcc5310d99047608e83b887fb20ec1fe48cb93d20c3406643b9812612f41dc48c58cea2314084885921ca2d3c3259288918b19d46e78b4f10d738e46c9480f9db243d4115480397d6105458847d392d6336a3d4c53b21fd15ae2da856a8ec3479420a88d8830f35f45e48da08307061c0c146538ca61e1a210ca0f084117463c4878b0f821e9c2e8864e8d9705f475188b317e918e604e896e8beb077c515414d982a0532218c5a30b3a231449c442d87960f2465c43fda1a618e45e04121999632f205cc01b0046048405c436595262a445418a990ec22a32123c03910fd029e1728365048e1a4451883650a721a4412380a70036097c038816705be0e3430e851f0926022c60640a786ca091c5f883650a72091c0538291092e0594348869b0d3a0e4412f82df05b2233430e8eb90d5e20ec24983bb0b960ff42168a6f101e31bc6ac8f75212510b62158f750c910ff61c8835500de2fa42158a41129229ec51c4365848e0b7c1b2807502c210b42998f811e76075c1c191470a92097c2e482d9158a1aec76883fc885b091c1b2816702c201d403882df00360e3412f832705b203bc75c85a10b5210c46ff83630322337c1b4832d09ce0f9c3e982490bca10b446588810f6e2f744f186cb153510c62d4838d0036303421885211f1241cc35144319d72154c2a78ac50d0a4adc1fec68d198e21aa1b2c247014e0c9c01242478bbe178c12385390b4e327c92b81670721091e2ef8327048e169c00d859d0b460b7c2f18365171e0e0466288f700a201d43ff815b06d2096416c890707fa1a8c38f86bb0cfe1a0c346880316fa1edc58f43fd8d2a17244ba84e9187e17d41fe87a886cb178c12385a3009e225c35a8b59171d091e193801b048e177c2ce85a3197e178c35a839116b20da2123c5df05b20b7c2f1839702ca12242d38259048e2eec175806b0f6e2f5c037890d0861091e1c88eb9072e12242d3851906ca154c1238bcd06822b1408d8b7d0f6e33b4369843100dd33b66768a13129e11aa676ccd322a60fea671c5df11a533363f38dce998f1a2c2c24cc58bc63f225ebc90d152911162228a12966b01ac61f4b1f8486)) (q (ReplayFast.packedGroup 6 0x60c49491a904a90646000808300b2054c06b81010322043c01c815705c6128c4038582832309740a980830002016411d818f01ae04040b5875517a5020e0418073032203f40ce419182a6020c0c8800102da052412e807700e6074c80f8581055a49a47e8847d03aa231c2c0909f0da20be448a81c30f66088657e8b490cf106460a9808304ba01dc81c4083800201640a9808304ba40e2041c00100b2054c000825d05be064429b837b064e0b6417282e11ede075c93c91471752412c66d82bf02d61dcc7e9809b039e03ec17e83bb05f60b14860924301061f9c12180f71286264414184351645020e5788cc3010608844dd81971b490b160eb904b247e0cea15fd18f0eaa3ef20c8c001071e054c2a582e50b05054e12b8fd102a6064403b807300da000412e82c502da0afc0e681d30292051c58d8351214e1434288851511f21b444f28c1711890b160a9807301fa0fc215fc15304ba01dc0c88073000205b40e681430292051c15f929f1eb219d486c9269170e1ecc17a837514b20b1457e43759b661a7c2e342f5881a2d246c842bf800205b40a3909b0292050c12e807715222d4415f8bf321b236ca15fca591662296456e81511be62c9a114c2bf0c6a37d20c8c2df04ae054c07f82e502a6056c0b0807700e6000412e8191039e0c9c68a82d90306141469a82f515e22d448fe82290a721a4430e851f011508a63db8b1d13aa0c2c579419182a6056c41f41538002016416f83270322000412e815305b20b9412b83750451054e19381910002097479c8101231e404416c82e504ae03540a9820305fa0bec2e68c690ad626ac0ba8a4a86eb03ec491419180020e5c85a819086e7090c46b419180020e5c12e8f390202463c80882df05b20b9412b8327204223c40a982fd0b2e0e5c170837106e62bc459680f72246430429d819086e746f428d8cd318d2233453d437197ce335a19dc8811a5d0bf662792970a0902ce0a480b325210be62c086590a6a457c45e42f598062aa46ef4229a12e05ac5488b51028634241b08ba283a3153c1ba4153a042336c089851f189e1f4a066cb610ac22d7a049c407003f024c2608e188003000407e801e815b147428a857c803f02b424c800100ee01cc12e801f08fa095c26291a90f65007e00080ad0932057400f88250f5e13b4039806d16f2058c0b3815310f201dc12e856900aa19bc11492a717ae496c0668858803f000407e8001015a01dc12e801f24d2074432f81d50fd222aa162c2cb164d0746056800102ba095c24c848900ee007c3d784ed03a201cc0368b7902c6059c12e91fd10f23ecc2b480550cde2e0c114861f21ca2b4c58c89d915ea2c5c36085b522f50746000815d0f5e0742114c56917060a820e8c00102ce02b443c92690ab601dc12e856915564a9c92d86a10dc220f45a68dd082a70744000415195de2962056c00100ee059c0ae849d02a203f40f4806d0f5e02b41048eb90a3215540598486815b07a403b8ef1015a2fe45d0880882a3000403b8d15000203fc07e888302ce01dc0a9816302ba01cc0368b7902a20fcc12e807700e647f448680b319b236f441d41d180ee01cc8fe4151800203fc039806d00ee03f45bc8883093a058c0b391fd07e609742c08a5915de054428c85110c5e20ec2908f6d06521a8469a83e919b217fa0a8cbb30da2439457e4145981632ca059c7af0fb502b693e8ef08003122412e83a501f6000405982c502ca248c0568499092e2ae411481510e1d02b61d280fb000202cc49188a102ca02246168229028a02b415688b718760a7a0a2c0b302b20e9400080fb058a248c1149173114205941148089185a487c45682f50a520a7c30b82f881670e940008089185a03ec12e814524b602cc24c8149092e1ce40b481a302e60b7c16c8327188617342b540b3828a0e940008089185a07ac12e80b323ea1bd401d8257178a0cec0e8849b0aca21320e8d279072212720a5cbc50742147c36840b3874a00040448c2d01f6142405982d904ae07444598bc4828b0e94000814508ee03ec0e88738828b0e9400080fb05fa05a40a2825702950bf61d28001011230b407d850901660b6412b8bc506761b3217cc691187d02b632d80ad067107460448c2d04ae0cec70c414b81122f144d0851706e502ce33188a9015b0be42cc4001874a03ec12e80010a6602b401c8159021e128c4038f81093615f2056c001074a09740a580ad1fa202ca0a5cc3109362f6a056c25d123a02b4061c49b24e902ce1d2800105fa14cc2ad80fb091209740af81a303a219ac251849706fe02cc1f3857b1e76075c0619147064e15240a588c70da21b4c12a87b706e102b612e80ad0166247484e851d0af910ae87382a486e32c5403742fd870a482a061c25d03ae175a000c0c306520bf406183a5216a03ec12b8ac9000200e40cecfd107e100067b68f8b23ea0e9485a839104ae2d7424b849b01f60974073869d06261a8469a8527123a20ec46380011dc2067217ecfd101860e9407d892323ea213208cc5a9197d030e16f81650f260e940b280c30936125c19390b5072203ec12e8eb904ae046429c83fd0d221a6c357829107be0bf4261837108a238c47ba84690ba610ac54a830b15e9174e50491cf140e15846fe84a11bf110ae269830916750dc66348f75033907ce51f81c11479) (ReplayFast.packedGroup 6 0x98e68f8d491a8e19d48674251a4ae0d2a036c2db00d908e63db8242844f027411c420582ee3eaa054c9c7002a24d410282270922122c4e789c9138218ac05488130ff2072a113c2a3139a005449a81df0152204c4d182271fa20c9416c832904b226e40648251139e44943c586e901ea017c3c98f0b10f63c6c8d34251884a1a4c14142279fa20a8c4e68263139e089c1284263934626f44dd82cb01520b949348259062626e40838263137d0a8e15189cf002a24d40ef90c90f161e9c2ea89a28547005449a81df21921e1439d877d054626f43c48733015249a41828fd1062626ec4df8f9f13962b1431589c9161a0b2c4d142a39e5202a421286850d06271c4df89cb0bfa133c7d6928713910a0e212856d00a902a64e086b710260a8c4e685bb0b7a02a44e7849b100a431a054c283002a2ec44e280a912690a8e2e782b10506271400a8935082602a606581df054602a407942b1939a0ae415889c68573273c35b849b05ca19ca158c015126a156c2d686b703be106488d90a3091611244e4916706f636ba141c5bf0b963bec14140a98562077c1518f3101961afc2d691251dfa1e143af83f906aa011489287890eea020401386b7102a20448b389c9138e188411380a9083e1b7a158c491138d0a8e06585ad0d6e1b94374875f0f160fe48928355091e459c4e44283802a24d2102c419139a0814128c5a71385089e11384d9138d089e4d18fd113760b44102822706520b644de862321f6271a113cfd113760b4435f8205002a24d40ef84fd044e27342b085d10c12271a113c6bf040a077c27e878b0dd20c6c4dd832704b2268c4dc82d1019203d402f80591382125c4e48969138d081620a8417139a097449a41fb8b1e4ad20f6c6c1220507ae8348b2c8357164c64b41a3922a451a0cec32725ad064637085a11759060e5ca83fe82df0a4c764415383d610cc117822d0db20b6a080c983013a27ba07ecaad0832256a07cc2d501f103ee005801300f103e65f782a281af089c3b240d5992a03a462b40d385720812061ccc3151d019603286db21d102d60e582b910f902c60588ca117b102c66938cd503263922056cd350da205fc344814b060102ae34b85a111a5020e68d8d1c80ef0ac4368407385661bc4085406d974a0b1a031c54303f50056000806d0162005409982c4802b01cc000806d015602c400a807705c2230c37a401580e6018c000806d015602c400a825d015a21a203bc06d000206ac03b80f9110501de000806d00e6005403180ab0162097405686f480e7018c03680150002097490c807300ee05840968a151dfe137c17080d680ef01cc000806d015602c419382e11186208a039c01500c609740d1406380da0054000825d00ee018c03982e1035e030c0b8407380c601dc000806d015602d4058880b144e1bd44cc80d509bd018e03b800100da02ac0588073064e0b84031882301ae1d3a039c077000201b405580b1002a09741bf849b02be49d407d886f02f61ff4403825122e501b60008101002a097407e80ad0fc601b40a9807301060f0c90740838002074c06987df02d901ce000825d002a03f405681010fc601cc2c0816102b6486416e81b5036e042c3e68b9d0fc22a0c3ab822508be020a0a9c00104ba005407e80ad02021f8c507410184ba005407e80ad0002463c080901106de034c06b81a3144d03f600a825d00ee463c080901106de03f406b816f05ca49d207ec00100ee404408080d31582463c12e849b24ea0c9c51340d78002034c06a87df204102ce0eb904a80c700040ab87fa802b000496b80150002056c03b80fd021634543f140158002054c00a8133057e0b7c00ac1530002060c00a80b3026204b40f68062816705a40b880b30a3a11e200ac18302a6000400a8131025a055c0c880639e7221d43f94015833a054c00080d70162060c055801502be03ec43782db05ca000405880ab02f613ac17087fd0302005405a825d04ae12741b68062833b054c00080d70162060c05582830029060e0a98001030602c40ce82bf058b04b40f642bf9a2a02ca0cec001030602ac05a80b1033a04b450a87811dfe05941b782e119e506760ce82e5057e0b84000818302be054c058886f02f61ff48b982d904ae12fc24e42bf8002060c141c15f1711060e0a980010202463c06980d50306345451340159046425c28e801484a3095c110c2d9040906b65788b2d2349054e0008153093606740998131025a07b424d810105ca3f520cec00102e205ac19387fa82a700040a9819d026604c409681ad03db28540c841ad9e7204043f98fd501da1b1c4178423108a217443188550c120b342078e2a833b054c00080e702e240cc0b480b3157e1fec00681e90a2a07b43a683190a4d054e00081530266055c098812d0306064626f8eff1755060e00081012022034c06a83271581054e06b90b51fa20e4400080d701f60e5c0af88db035a102c1b3850902f6060447280b504ba0b641fe883b04a2200c3818dd081af0004080832719e102ce5cd800081070bc425b40018106035c0c88073033a020c0a981910002035c11d818f04ba01dc2c081d5016611f4463909f00e601b47fc8fe30306279461480191ff241dc48a81c304aa088c13b82a10441060e0a981910002097403b85811ff23f8c04180d70476063c5e8815b0f9a))) (q (q (ReplayFast.packedGroup 6 0x17dc19e85fb0fba4a4c685869b0572115c0b18d0c874318340b38343066a0e042fd816306521a746e08d0d1ac2379c8a5845b17690d0e2ff8d90866b17ec30681670bf217dc017852f06861d143ce87430d8a0e0419e861704be173c194833507c615042b1869d12e90cd60b385f90bee17ec6a883a1066a0fac44c8cef1105185e306838120ee096445a460d803e17ee0b383bb1fb20e942fc85f70bf60f2c2ff45f78bee32aa1d2c3a51b6d17fe4908d588bf736441e58caa8bf33bd40428087110517de65d820f1949104e49d89f1082627e2236c3c503f611b493045f1849a32122f3c93b13f6318c4f845d996b2081a14ac2951d9115ce22b85728baf3dcc8aa806a8bab2ab404e89ec8ba31744172866e8ba30b9433985d10ba7005400d86190c2a1ed416e45d1990649a22e3c5c724d1173601a8ec88b8f18b400a801b0d3a22ac3eb91a900a916ee5a6825d20b5167e1aa918c8b332a5426d84cf015230e454c459788262ad22c9c0372491162e4ce8419172115f62df9077189915e602f80588ae71154687456da49a148a2b5c24d202d15a600a837d014d0a1e00a88a284f709ec1438cfa8a53027c26e865309f10afe3f582bf01510ac6158886a896b0f5425a45278c12188c32843398a7220cc3c1833888030bf47a690f881bb03742004441891e13ea211c4230ae611642208e8c88a720c4229844d1c990ee64458ef480cb0ee46134045808a0192291c015014d147687a926b1ec50ade15b88f0855f0abc39245159e4e1cc43e7450d8c462a7a066c0cd14b512d625a8c2289d71d8412e83e6800305242518000898b005405f43978a660e5a102c4d704090ad635b82b48983014c87b44bf8b223f1206dc5c501b507e629a81f88977162c589420783d2081a25cc4bb120111ae13c846a81cf039c49f44b78a7a246a05dcbbd0b3d000600080ba85ef17ec17b43cf95ca0f3a254c5350ea5121e29c8c0e88ff00544a3444395f620dc2088c2a8867023411643b185c225ca1aec03d1d890cae2198a8e861727fc0548443128d023e1db808f07610bb62f18a30844f388c1138d0f0882376a113c43f08b2341a06bd21f1ec6035c2c241918b5212a41ae81908307159479d40e1a43e476a06bc00923fd02f612484f6816b14cc05a85e310763c344938c312282148c2c681cb0aca18ac02c847d002a23d496b88b506521a8486b883d1ba102d62f18bd2803f007c41d8015044e2f6c05a80fb065249a416f82d902c22f1c57c827311ed02d600a801f016a2f6c52a884f07f502d600f8aa5002a089c195825f048a11fa00fc01512f6007c05a8b3f0bc6096452a8adb0b7202f404c884920d60fec4bc86e4817b089c00a8aa5003e096456d8a550bc602d459f897b03be0ca405e871d0e4e1bac75d805f05b2220462183fa817b2a94113821b110102d600f82591f2a2a9400a822711d602f4440401f802a416c2df8aa5044e23ac2ce85a3017a007c4f388a3065209647ca80d703061014341910101c202d44748b3713d60c2c66040d7844e096456d8f950bc6005447580bd003e228c4f385bf154a121c5ae925d01ae073c55d8f670d062cdc5a1821d06160bb2243c5bf193e167455282270bc609647ca8b5d15b6035c24386830d0a1a545a18b3709a6381a243c6a309722e1a00fc5a30b3a16fc92882590bc6060c5ae80d7003e1ad44748b8715761fd43658710803f1ac434a8ea10376007c38840bd8b7e02fc41a924b017a494401c8f0f0306497448786951129089e00a897b0d3a0c74189831b13ce02fc4518b3702ea076c57c8aa5060a089c3908cbd0dfa0c9c0cc828b19550cae04c8b45017e25ec9288ec306563c3c59f840315b511fe427888088f332ec6b882331b5111de2d4852111a511a67e290fd1886024415b810a88a303d437685d8886b20f415c443392da02744ea44238ae6345a20fc38500b1103e49c8eb8881b159411280588817096416c909a881314cc8188cad0af1035e12e801b01ad06561828195037a02a2203cf8d05810b1e35886b7058d06c60d88ad487fb42d405343f1829a10ba1b6c015003606e40de8f55010e05ec0198d3a81a3005400d849b02da05c403a843302920fc47ac8675253e3fe4068825f028a19cc24982350c523e2429e836c87e30fc433383f287e3126c1f883fd0ae215d424d8ff91fc6101c00a801b093601c403a89e51086189c1b6825e880f005400d807500e21ff444343fd85ca24b21f8c2e502e10f9e61e84170812257a1f1c20f1aad0e965028d8a81a30b9406843978a760e5a1afc5e706bd0e868a58d8c8243048465b438f97fe2e8a151c2eb05450cd66c88d8b005e0cd217ec58f05f90cd66cb8d8d1aa2363c297833486eb0974511436f84121464306436d865a1ed406d40d38d620a9c06942b5856a21421b3cf59253e2f821a8c1d3048e21fc01990208697105c87d433b972a441a18cccbf08fd088e00c800904461e82180c3e30516326c3a342fd8a760f5c2d542fb802a0e0c8f342f9809e1c2205cc04f03d200cc07f816102b6222c05c8d0102150bd6316866e85e300540968a8a85c7005465142dd802a097a03cc01500f10b56019875108cd074646981d0858f072c19c8ff10a550b16170877a857f1fbc55942b99b2a357c6f142b1988a4a22151cce10da10a0e0de80b10151) (ReplayFast.packedGroup 6 0x37c208fc30713f601c403a84971bfe005400d8149042e3c6c3e180d909020ecc16c811f23c20e0c3a08ef10db2104c69b915104da190210bc9f9060e27ec4d6805f1d0a278413182cf13a214540f88713042d098e17789f9060e27ec4d680151276017c16782630f210c1e0a482e51e6a1e5c1ac42ef802a24ec038807500360314065873913e206141b1880e84c727ec4d68015127601c403a805f092e006c0ef826313f22f0c46a89f106c6478406c89e11daa27440718ed904561ce40c290f484c7125c00089ad1bfe096480e89d1047249cc4f081f11be213c46f7423984b2274405489ad05b20c9c4f081f1120e1c620ddccf50922122c5bb4085806a03fc3858751010a0f0a0d9c20f1ac5050e4da89af126604ee0ef8e3680ef16a42d0843e801f3f44007816d03a60ecc3ec8f7f0a32231c2a885551fc6096402f81ef0da219cc03e813b048601dc60d8306827719cc03e88d100de098c4b883290d32108c5768b1914760b3c3e2400f801e050c0b0813a801f013c01a807902c605840aa80150036050c09982ef001e114c3fe898d010a0c440dd414382c205540278143036608a410141b3809e00d40b18161002a006c0d9824b13c906ce01a80190629050e7e885cc827706cc194407789120ecc84d8f7f0a32092c7f187d902760b7c1938077047104ee4638489076605b40a1842b04861b4409d83068767051c1d9425383be158412d88d501d6374a105c5190bde094c1054475802a006c0a48f211eae05b40288eef0e8111ce550849c868f1794196434188e64b02095c4b91202176c09584750ddd09de609838b02ce0974332853502c63fd486f80fb0b7a152403e857f0d720d0413b829c831f14c41a340af854e3c6a02ec691094a072c35a853922821a741708435002a3f4416e85cb00ba063c277824f07ca02bc2f984df0652160c053897d030e12b65fb8dd280bb1a4425281cb0d6a0b742e5824d0d3a0054928869b0a72450430782e1086a06f47558ea120fa3e0c17784ad0bba0624038805d06f2131c5068649132a124457844c791023332256c1bb02fa49ea252cfd10bda14e430e84358c321a4434e82e1086a16743fa86b4888b42d489181bc886b1a442e988b125ad10b6765800b21b1063e11d818f0f690ed60ab815502b2016218fc1570949054e046815286070c7c15242ef826221ca0b4c685095900c6937905a802f177c35086970b46163c12e801b1156234c3fa830300620ed42028327039e31ec00b8ee08063097400d858f0b461a5c35088ed11560bbc21a848906061fd4469869d0b9e178c1da9077080a06745cc8327039e074c63d80bf06363b840358f79177605a429f8fd9066a11148728859245e10b4018888c866b3f6419a40178036127400b43b58b46097400d858f0d2e234c35083b50c66006448044358606168c2f192568607168c12e801b0b1e22ac3fa869711a623b434e86a11d722cd45ab86330bc6131c87a83b710320674193800906060c6c2ca91e924920e044298021060e10d426a44c78d421a5c2d1825d0036163c45587f511a623b459a84c70a9e3ae4193859500a242f403a81848b2b097400d805903ca0de41a7800703a10bbe3fa88d305d62d5c21782ef098e023a2c3c15709bd15f612e801b0afa161c30a859d06731a4419c45878afa197430786670cd214e412e801b0c2a1e0c488457da16a169c2f1857d064e49a22bec25d106a177c449867517c217e40f2456f85461eda283c379208507de34881f689ff1994176c69105d913ae29c85a1194d06be0d782e2894f178c12842f78a62309c7a487450a0e3b32161c6b105ee0b0a157c2af0f1d114e03a80710fbe21a2223ccff1a42111a113c45319fd06de80a81b7218206dc11384a709363f6424b837909fe33c40da8fcb103a05f42e189610d363f442758c7f00de158c54c8a8d03822a5a2b1c585110113ae00a894f116a13ac12c86950d6a034c0f544ff8d4206da253c1b723ae06dc7aa9130844f427c8598f55241d06de80a924d218a00f40db81bd11ca073c276869d044d0cd619a83a488e3001c008856e866700540b5807100ea21fc3ff4307850a23448728b31237d04ee687843b1bb503d656e82dd01ea15dc24d818f0bbe168c2ce891081eb00544b381df002a259c07a841702762b7a0fac37f070a15f41c581e48277169c16e40f5950a2b9c07a805f02763c1c02c82df064e2b4c6e78da1091e0c341838ae313a62b640a49097025a416416d833310a21654627413b81ea017c5738add0d7e28b409d8489092e13fc57187891efa1ccc2ad821121122b5c16c890481eb2b9c35f81f50912419407a41f585ba28b40fa8ae308e230942f1834288e30b6416f832715a631bc0b0818718fe115e2f98273045b3fc400c822d023507d609d8ae7091e3dac7128c8f0c020b7c19381611a122b4a07acae715ba0b7435f801512ce122424b84ff174e2b8c3c58ae10c421ba407a80c5039211c47a6413b95ce28b41688fd115a5001631183230ac210640ef86bd0b66096c5dc88d511e63b5c01387ab0f62018439987c10e7e04ec3278bbf0c0e180c04084a70b0e07d400290990cf910a6011842910cd10fe467889087430e8421191b91a1d0f8e47488508743108c68b8d0f087e34f219ac015066a1d0c36283a0866b059c1a183350bf2)) (q (ReplayFast.packedGroup 6 0x4d6429813484af1b840e542538036058448a8711080a214c02892a708fa1d047ab42278b1e005c2d54219802a2fa2108c1cb1eb212a43384209926e2eda0c6c84f2582416a072c5c10b7e03920c1cb5d238610120adc161037905261ff80dd02262f3a085c01512f901a6034832881ef10e43bc4069a4d20b7c0b08cff23aa056c1be8387213e00dc085853d1d96195c034829102922e8c5f680f71b3a35d46d1843b0ef211942b085a717150526085853d23aa0df41c3815b00d200dc7658015048638ec2d3839317d1042e8ea816106fa0e1c00a909f006e042c69181490a76169c3a6414982921edc1478ecf044d05261f88447186e1922085c06f0f6e342463f814d07e2267c223858b15ee105c27892c116e60f546d340b9825e044c1fb406384ee263a001c7290e560aa4107839f0006018a04bccff1b1209f46ba407b829211d42424047804e19ea01ac64505ed004600a81e904be0934008804f006a16842d488df012e148201ac011009e097c10c824b049a434c7bf82d925ae0bd405f83290d3a0c6c3508697115602bc15e8637021622640238b1b00f20f1401a8bc700022a9445a8c1f0c7233a2023c04f03d222d403a88bb00f6011c0b18d37084201bc2038e26808f02fc1f78083057e227a008c18d0022143c2d0860f0172225c865804681730634008860f0b42163412f824d00b24b5c244818311720ca434e831b01720cf489188b5183e24144d38a37057625220c6c09704bd004600889270b5614e429d80470172016c75c923304220bd405780ee81730e4496b80bf116a015e4518cb4808f029c1048a551432252c52e8a5701423b0a008c25f049a09140f485a9008e1764448832d0a4215ec17588df0022004c05c83270d463ea40c680568173097c126806b008e016496b8eb30d76246488482fd072211ca023c493008d025e2a885550b920a9c3428ac51606145c3d2854d0aae14640ff82450496095c869809704a611ac7e8811b01723bbc17c8d2524f502e605c866d112502e603780251a6e2c8405c84c684a73f4408d8be91d3e05843db40978aa2155428b87a51606095c2a68557012e25f41ca849b0049025e7e885510aaa2c0c15386850a2e1e9428c846b04ae091404b8a391426252452092811101025e0ff82450a32155428b87a50236154458182a70d0a11ac8698257049617242a68557120a368412980970722009424a83e507ae231c44085991801094e100824b03fe15442aa897d054e1a1458185170f4a1534194836f17ce174416f8b0100de2bec129896c8413097c104850f0b1e16843078897000e20d41a783968413093412290050982042c19380ed041216a4290832d0396237c24982eb0e3e00440098fa9031b1384273818c84134014260810b0b56297c29d8209112e20d41cbca01003d082612683270b920b641048011106a11b400f4097812e0b841cb85210b56005412f80a7049a0f8438f81ca891b01c403a881a8903183c7e2808d0b0a09244c9810a88a3373c0758c72887f005489180a6884b027c05080a888470274382441f802a03ba209c00112fe02a217ac62d17820bd2203c2c925a10fbe87582a100dd0f7e629838d0aae24e21c9d07705b90dde1ef8f0c86bf427c20f41a7834e042a1acc3a9117d0ce60ef90a286470bf48d883fe862b09bc27a8272862309e42b7828885df253c9608a6885770774294426386f2405211cc691092613aa111c69b0d4203ba110c1df08a1087e24c8f7284333f8c2f1901f1e761dfc1268424815f1a5c47080af05760934455421782ca1eda10acc6717f63162108cef106ee154c20341f58a5a1e8a08fc4a50e3d01860ba821d043d0016355823e8003047c12e8217135a0014111800113ea18ec414825913a201842f385bf03ea278416c88ed065107d60f890890e6a1c5410a4061844626b40fa855f0aba156c08f825913a2097405f82171276001400089f50c42209c0308211043227840a09089055e1cdc39885b90b6e1ddc3df870720520d7c1f7421980be0b6465580eb120907d608f825913a2097405f893b03be088c35f8217135a001400089f51efa20344f3841113c227c416c821900be03ac78381f519a1086611186bf135a00044fa8217000a188432a87c90e2e086210bc00104c627d208fc00113ea088c08f82230c7626b45e189f9000a00044fa8621123e1f1c3c68015047224ea08fc48d13e5001610b82228003279c4d68005029237fc24b811f00020964783919f01522744110832713c207c438c82cf8b2210ca002c0151276088c31d8827105627e40a48497023e26b4783919f02d62f0c4f082c905be3b544eb89d1000a27c41b180e31db2420c39c866106ba12f41c99279076d088e17782cf13f2005449d841903be1b044fd882913ce0c1c24d89f5044627c406585b30b8e01644f0805f00ea01c419181410c4a3cc43c886e5099a1d7c3678795177e19dc2558399117627da111c9e713f60b3c00a882904be126c07185cb0b8e016403a807113ca0c4435888e104460512188c49b0ce6210c29a838309262f2a167c9fb10520bbc16789e685df0b944fd42cf8aee09b63fb859d0b46146419c88a684c7122c4f94239891e484210bc9ad05a23f444eb411f935a01c424b8dff00020c1c4fd811f04b2274478d82391d0a278416781f1233a) (ReplayFast.packedGroup 6 0x4b4098859102a5024e1da8133025a04c400a801b019a0ca40b2926905b20c5402e925101860b7436c831f03b206a408f813f0d46183c3d08f4b00b6004429085a90125030e00d85df0b4e16742d185db2246120c0538b510185033619480cd025a04c400a80a707fa4304921844507620dac2d3805d027e00443d082dc819b0ed400a9269065205940b082d9019a0b742f1814f039e23c40d685a7048d053e1948131019a0b742ef816524d20ed4099812d002a006c0ec8587035205f40c08af10bb62d4408f814e819b49a41da8133025a04c412c86d90b0207642c381a90302250c23c8151099e0332161c52d169505fe288817e800709fc00142b7839a0ada147c59108d10a2e00a835080c70e2c03140e584ba039213ec015003508fe09f889c846b168423b4195899a065206ac03701a9024e0e78092845f24245c142298d62240a10bc45b060102ae2d480aa841b051c114420784f23012100c591097503fe07f82d482bb144c5a9405582ce0152081c27f051633ea02ac103002a01541c0838b02ba097c83b8201040e06cc5378dd4840f01541c0801502ba097c83b8010840301541c0801502ba097c83b849709360e2c1c381630206017c2448201040e08344ca801106850836106864908b600441d2420d9a1621641a189130be2092c64388c91b99081e03081ed14de244c22d8a6d174e2542100ccfd0402018453786451a710806008820082bb015419482590bbe169c0ae41b39b3206cc6f3420199fa34341078cf882bb01d41c583870702005400d815d02c621fc47686a101be426c1e283ff066a253c17a405580aa178c00a801b04da01542ef8329002a006c24e85a30b3a1a5c46940558652072c0ae8163002a040c7e880548397245c8d4865f11550156189825f00aa080442c810b20ee038c2e58145255e0b0c0e5420199ca12b202ac25f00aa224c0a2823512fa0d0c42c8a348317343c6c3827d050905fe28f85f3125d040e0b383f281bf168c113832881b732ac1478cbc818f2c244b740b7816e104a051c42512ca028c4a240b7884a028c4ac4061944a02dc4db80db00c22a0405b89b7002a255c0638fee80c302dc4db8a25018e037c53f825d12ae169c5358417144a02dc4db84dd103e1c9c39e8fd104b228bc064806114a60c4c192818a81bf09744ab85a714d6105c51280b7136e137404e817701be1ab4064820681bf02dc4db8a25018f0c3445240b7802a02dc5358a2501be2a0420a831d10c2255c92881df0142085c53f91c11a3218f47f286ab0b6216bc3c287870f161df43ad86e907a60f444738f610a5e00ac1ce81c7018e1e6c08184b0816f02dc54080df841a4b5a05bc015063a139c08f92d70b9e289412f925114fe037c0be817f016e069411f8942834b09241178681039502de12f84e7023e218c05b81a50ffa0aec1268201039616a429040df90c606e40ec80df063d08fe2678a76842f136453b420d84ba255c2d38a6b082e077c12c8327144a28bc05080c9208e1b943748f270f16494453f84d109fa1aa411f821b043a4164529420784b228ba06dc4db14ed034e61b88b48107036c2e788ff202a020c2ef85e30a76167424d89108107020c06983288243098c92980588107036c2e788ff0a76020c090855716ba3ae429088dc82434054041826301b6097492985cf11fe177c2f1853b0b3a327c1b482070376235c4a68a6b08a20482103d01501b609741fe408381b6178c29d808304a107ae2ef85e311361ad2041c0d30106036c12e85df0a7642d43a68007001207ac44b90fd0d6a1724222868306764b0441e894307cd07ae29d874d0016002489190b51fb2034c06d85cf11fe177c2f181eb0b36163c1db84b90fa210042189101039e074c2598ee120f21a6c10b88d883d714ec041874d001242d47ec80d301b609742f192c105de0f9c12c81ea81a7020c06d85cf11fe14ec11380d3040e3f641318327258209742f1820d129d081e06d853b0bc60c9c02c859304a1034e34b85df0a76167486588de8107020c19380db0b3a14ec17c80d3040e0d3a069c0d30a76129c06d434f81b6177c29d85cf11fe167417c88e911a61ad42f180d3122209749298c9f187e2d5c1fd86a317ce28dc860895285f3036c2e788ff0a7616742ef85e301a6244480a825d0d621484342868305f20da42ac925307f629ac5328a4d14ce070453142f981a6036c2ce90150bc614ec2ec925681a7036c2ce85cf11fe178c29d90b504c6448c06986b10a421a1434a85590f5a0bde00e81bd110202a2069d0b51fb2036c04185e30d6a0964069819b097e41a4048850885eb173c47f869d11da216417a8905068623bc84d42f5863628da041c0db0b9e23fc2ef85e30a76448c3a68fbd0012002c01b89051436298c2ce80831102096483440838d2e1a8434e88d31202020a15ec1bd1525066e44083fb1435036e00a882d0a76434c29082fd0b561ea412f84030022036c623888f039e066c50d8a6111021a8418e84c91ba220e4000419b85fa097c201801103360c9c45a91a7213e0d0a0cdc53b04be0bf420180110b56036c44787a90652109c0cd8b2d07f625742cb8ab0833714ec2d5825f05fa100c0088c470652037c21381670336164c92b42bb863a017438f813f1f0a22542408254852313341f4428f84fe32a213bccc91b5d)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c172849d16a23d54810814b0fa62e8c066ca350bc6235a031c01507fa169c21f80630a4502ce28281e10865018e2d38259064e0b7c16c801500c604cc0da81bd180e33c47e58379030205f426680cd1e9a06dc1048563030e0d92031c5e30b4e02cc12c832705be0b641728015003614ec2ef8063000e0024005820320d22144068837903d60b1c1b887b7037202dc28d40d1802a425c1ca8c9f06e21edc1b981b88167169c2b64063a18a148a026c25905b2102c15b81a9020d004e0098bfd002a2f6c2918c328097088c204401380262ff45ed85231e1a27a41944013802a034c0098535024e012c0ee82fb002a017c2ad8a6316e2261c0688b6520ee407c07a82ad1daa2caa025c0130a6a077403182fb002a006c025804d24f220040dd404d809a186c009404d8096004c0ee82fb002a2ff42ad80b308be10d430a8001009a04946d78d05086e3de46e6404b83ba018c6e7401383ba018c0ec813d0026077403182fb17fa00542ad814d23ba037402580710b02094c59f8b4511e625ea06ec13d01260004009812f03ba0bec00a801b0ab604d406e81a3130a48f44c441a3827a005400d801303ba0bec097813501ba2ff48ee855b091612440d188f316ea117c5bd41a396ce117c5b5414d825e006c02f8b71130e2d04068807116ca04d406e413d80260b7c0ee80632036004c1508bf907660a9418782a1085612cc28881a28027077417d801500be156c00981c3029a41dc193816118fe2c2c4b78ad10b6a04f20a6c161160a018c17d8bfd21d605345928b648387004c0ee806305f62ff400a805f0ab605840e190eb029a2c945b880d1130d070e58580d112dd04f6064822081a3032c2d982208027077403182fb17fa00542ad801300f204f400c81d510b22c1c02681c31caa00041f8849101a20fba0eac09310b504f603c801b08a6000402686c310e22162026ca37161625bc583923d1e262c1483b8ad0802701c4027804d002607542c0813d04e61b0c57c406397fa00541c5806302ce058c0ea858101f63bbc233807910b2087c32f804f0fe22ecc4868b0683bb01d45ed41d99b9e0054069c84f0706034a0dcc949082e28da072c0e50d1904c609889b5063a29d40dc8a7d099e00544aa81df24d201843dc84910f121f041948fd105920b645208527149106e609889b501260604272831d037104c653a801512aa076c0ee80610262294426d87b90f0e1be41328fd1148104c60ee806114ea3f44520860903b229e400a895503b607b426d8131059a0c9452441dda1e229d40ec8a790916136c00a895503b629447e88a411e9e1a9c37c8a7d0f0e13e4534900d14dd076600a895503b629d426d8fd1148207640ee806103da1ee430487890f0e1f0437c8f4f14a20c4c192832914920b247e741dd893218ac0ee41d994ea124452e830700c1033e04980ce81a3024c06841c9863a0db2072c26f01ca34d20e0c88b201106a6049816a81cf0054073899e80cf06a424d805900ea171c00d909f1fc615d411581c1122a1e8412a892d24d2006404280670b4243e435080b4838315c400d88050b8a07e20d4c49b10f219d20d2c20d213506265228270816b0fa405a417f8a963eba0bdc497085d03f60bf876a814f044c0498136800b00540c48a0d046203f43de81a50152001456584e107522a741b5818500ea0d241f480a7029d001656184db002a062450689630822105c0bd8ac70916077c0bb8005159a171c54f814107361a943b887851f3100160bb817b158e107426d848b07ba18840e0886d0f121e141aa87751e4e1df483b846f095e081454381c90e3600120d2c0150312283411880fd02f62b1c561848b12c6077c0ec903d05ba139c565907701c610741aa84ed10da3a2c24d8acc83130624054831d031202a40d48ab509ce49a45668093158605ec56382d7034a2a8c0c081c1159506a60d48ac2831300544b181db158605ec56384db091613e43c487870f821be47e88a9b1e9e2a8c1928313065243c459982c9048e2b320bdcac302f602a41428189159a12640ee41899fa22a6c092828509b60f7424886090f121dbc230841b03122ab2142c61f0c6e18ac54f8acd07ba12443c487c11fa22a6c16682478c1219420bdcac302f6139c55a81a9802a258c7e8888925ae2a6c56682c905b214341a5417b85ba024c96b831d05b206a40d282bb02f63ae43f292c51559077622f830705ca11d20ecc4cf207a2b2a05bc413016e031a048c0910719062e0c5828483430eec05f83c48317040c0c5409585fa100c16e409180aa0e42044c009003204dc0d081d901220254044801d1ba2133c7f489da83b342d415e41a18012006409b89d9216a007207cc1a10126068418e84cd037205ec44a92d70352017409f831101f24aaa0d4c181034b024c0dc41a187762a9a0a9c1a502a606842708a1a8343105c20a8375128d054e0d280a903ba133400a894709c2286c1858a1f02a6068407981c70192458c50886c104b2288a0d0c6e70dd21be43c581a107ba0c149348060834b11fc26684e9229e288c3608f4108321e2c3d383db1e86486c50884031439054e0928fd1142505463f48564829f00540e688c11f1504ce6038333069904c624790811f361102096c015003611c208fc1a504a9033616d8d34818734dc03040938186067404940c3876a) (ReplayFast.packedGroup 6 0x8ac151851c80e3005401983270262018c63f825f05be28dc509894901f202847a08ec30f0e419c51c401d80fa01c42448063006601a41fd80150a460d241bc83e107ca097c1939077058a050c0b2801c80fb01c4244806300d20fec01981310d8200544a5806324221e2c3d38f431452077c00d83271c6e3f9c52b85ad00fa41da038c06300d20fec01c807101120f841f280330262018c00a832704be41dc4a58a1914ae22047618caf0e9102260198131002a252c12f907714ae16cc7618857108202641cc829080e300e4019806900c6005400d83fb064e097c03885cb00fb100c071807c80e300cc0988355002a252c0298a56807301a4031852307c20f94038859307f600e2029c6c1148500e601981310b260d5417e801500c6097c201832707ca0f8400d82e500720b6416f81ed00a6220423f8a431439014e1f0859104923f14117823900a61dcc0c3808880e30054031832700d2006c1ca807102c22dbc00e80a9110216443458fc50b0a123444340b39b4222040ca40ad803a269a034c5e3015a01a421380150036306481c40ad80c601a40568bf117a6109c2998015003616040eb8523070a0dec40083e10d760b7c23582431b9d02b634b8225146101a65f88bd32352148c1f080b280c702b429180630bc62f4c1f08bf100d202ce193813e80d3005405680630bc6148c1bd8bf1012a14ec1c28389084e2f4c1f283e1007224f43248a0d05fa006c60c857b1f2e075c2a488ab100205e476883a100d23f143b3406992862bc426b8b9280c70054056806900c6097a034c015015a148c193825905fa100c45a8a6f141a0f94059806900222cb2034c015015a148c12c82fd0806192419388b507ca28341f08a6f0166250c0b38af10896113403480bb02b624f205dc30d032e2fa465e8299193102ce291825905fa100c45a83e107ca0c9c29d801b0b220a3c1248caf06d224f405981670ad2244411f84870d220b7c18b40b38166146c0cb8c68815b02b42d380ba815b00544be8fed002a02ec1eb80ac81770054019884e81670a3c71840ad8a46006c4be825f0806038c83b85cb064e01f61ed858f0756014e2d482390bb21c7c35d811e809b2d0401fc03f16e60b9400a8a6311fa3f444448b070fae02fc15f9221165500fe00a898703be298c31d804d092e2db47e88b0705a200fc50188851ef900fe5318fd1160e0b4412c803e809b298c7e88b0705a218ec00a898703be2acc01f825916e2280c4428f7d16da484c5b288d511e6096c02f84cd013200e43f5403f802a097c03192d7017e0afc655403981264802019c2d905be096400f80930072178c00f816100660b642ef88af012600540ab88c105be018c12c8327007e169c27b80b2807f00fc5474033803e059416c85df115e178c0ab81610066018c12c832705ca005400d804d0a7202ec0688c9f0b3a217a026c01f02ca013201fccd3143100e67858202803f018c12c832705be0b6401c805300fa13dc029803f0072018c19380150036007c81085df0a72124c02e85a7193e2f2c2dd80bf1101007e01f8039002a01742d381c1003d014e029803f007200cc0318259064e0b640b3815f015a156c00a80bb80ba13dc2d38107018202ce4408b2d0b4902b601c8259064e0b7c16c82e506c217cc116407d802a0d845ff80fb2041014e172803905be096419382d908ae014c19385e311ed014e03182df146a0b9416f806f007e00e4300806304b20c9c16c82c9002a25b45748acf0c4603240f880530c9e1efc7938731047a0aac10d821d04c23ea4579405385b20b7c0318ae904b22b3c0f882e500de188c00a896d00720b2435482af028201f457f403f85ca0b6416f8063151e00e4193803f1042014c0e9815f071d014e1728063007e208416c82df151e00e412c8327016628ac24e8ba2807f01f401cc2df00c60c9c16c8015003600e454787b701ca00fc2d186850b3a338a01fc039064e0b7c16c82e500c62a3c12c803f02be02cc3db85df05d6046a01cc03f02be018c0b3803905be0c9c16c80530f6e039412c85df04020bac219811a80a7096416785e31102110c51a8b2d0406014c0c1403f85be018c12c832705ca02b40b59021212e0adc2ef85e3007d02b617282df064e018c01980d3015a00e412c80151dde119c8f38c49039e177c05d8311021102b616f8063064e0b94069803905be018c12c832705ca177c2f1801f02d6408484b82b7007f0c4408488d71469007e031832705be0b6400a840b01f62c6c00f403985be018c12c832705b20b9400a80390b4e212c05f88350516425c10180ad0f6e042406640398066057c00a85a710fd00ce0318259064e0b7c16c82e5000e002c101803902c200cc0b38037003e00fc069ca8f1552342201fc01505ca0b6416f832700c6002c12c8007040600e40b08033006e007c0b3801b0bbe14e464f859d0d36217c141401f84b200fc12c89070b4e1a6c00f83cf128500fe2ef890710a21c643db8d12807300e412c82d9000e080c0048063064e0b9401f816504b2178c83481ad1552034646b8a18807f00e4031803f0077169c80a403984b20b6400382030016018c19382df007200ec06890970bbe178c428807d0f6e28d457e83fb04d2110c25c834080fb177c16f82e5002a006c03e876481a300e412c82d9000e080c0058063064e)) (q (ReplayFast.packedGroup 6 0x7e00f8daf0092007484f8343015e00dc1228ecf216a1a7417b40af806e427c1a1804f00f20e1c42c86751a6e0fbc03780af054901266d7801d009100b648280991ba9007e0168daf003e0122045cdfb190231f41078c928093469c48285370bc601c41c28604805b00b46d7401f803e0b72020c1a5068500b600e909f068600dc84d804f00f20e1c1d940278722252a006c3f10741001e29d90a100120f940148e93003a085401383e107ae14ec6368c5918f231d40408193005a1164638804118ee0e149048007001600348528c6b009215342b5812a809331b41988c6103c6012479e810518ca17f4801876880830f8463a8c5908b20f5c6368c6f077600742968c670c8a022c635854100821e7c2b3408b86f22962020c54107da07f40204029804e00241f083d7077614ec00e86f30eb20de46338c7718d631bc6368c7918ea1914296854101020fb42b3879b0d8a3b4c1ad83a308c6127c250910f18e1009e00483e518a1002685a91231fb2009c0148ecf019632346288009010603441e080b28053022c01440b381d2322a045c0271fb2020c85a808b079a3142045d0b50a761d3401380cb01a9011640b83cd019100a60138fd92246020c13190b50a76324462a83c71912089c2cd80b2804f42cc7ec91230106098c85a801d019a034c0148045079a378c6f28631004d01166e989051baa34146e888590c8a022c22c86c88053007485a826322463f648598083019a034c02280cb0051034e74980c9197632c465e887703e9011685a8083019a14ec3a680092166448c1e080d11b92032c02240d1802a14ec00e84b524c2089c8f68c39051202da066c01d195636441e68eb31b2900a66e98dd51b9a36440148d048197032c29d874d001a002c2ce85df170a240434188d28197405429d874d001620ec24b8f72808b372c6e280291a05009e85a8cb9004e098c6df852d0c8a01140758dd0819330d465540c58cea34dc361806e801f003c3d040ada0be10bc14f409f99ca2fa41bf90768133026429a85e103ee0bb204cc2ed003a13fc2b885770cb2005412f806704920842047c8f5179640ec047408b98de36ec5ea8d0480fb245496a825680e70224504801500fa01cc056804d017e027a039c07d16aa02b400a899b00e601f40608b3d002a266c0458b81019603245c88175064203140ed88e30e0a1ab4473813909a61b9c3748b8d0df21e2c3418199224a0ebc0918489091e05ac0968099171503260ba8321002a266c0ed88e30fae0c1c5978b8b000a0504211408b802a022c0648b908117030459e80c500fa18ec35f80cd171a1a0c1ac83a90116130c5c5850b0eea106c247859e819b00544cd92850f0e1be46108ac281830c4c05dc01d065101f603e8089141101f600a8b550c92032403e84cd09e2134c05d8b8c80fb0014060801516aa19240648b91019a01f2060c30d018101f600a899b013a3fcc59e8417009a19240ed84f3184207140b98b8d0d1e01f41d48b8b09961884220848f1fad033637c87870dee1df400a899b03b6105c324804d16aa03245c884fb088212245c5836324c601f445f841b18122e32064c2e5093649a42e3825f00b232cc071814500ea0bca056c0051fa22c6418680c9009a00544cd809d09c22e3431f86f90f0e1bec3748177099a3c8c07880ad0912017c5c882e500b1032626680051fa22c641868015133602740ed84170192071c0ba80f3167a1ba4878878b24fe2e42064c0151336105c002809d03b6067c7918feb0df6122435f86e9172203c41728578813f00544cd809f09ba32e2062c30901833f4458c407d802a01f432440bb802a266c5aa8417009a19245c8808b06b20ea428587751716453488440ad8d7e00544cd81df224a13f49428489099a28245aa80930391022e5c886bf0f121d8c00a899b11c6022c1cc83a9075a2e048ab83f50912123c1aa8b8b02322c8204cc0750851022e3e584e10d06138c5c886bf0f1200544cd88e30116455c5aa8b8106d622ec1a48075003a053c1f4408b89c244245c88763002a266c4718489091e2d545c5835917021924065808b06aa11ec1fc85ad1589022e6ff87cb039a121435b82348113007496b407d86b22d52039c09d158501c600e805880db14ac5814069812605ba031c09306b900e602e80be8067079c6be401d803a0a3c019801504be0b646598010803b00cc00a801d00aa01b4193806300720b94077406380660074036832700d2018c16f82e502c231fc256406d8a72180400e80550066018c00a82c904be1a44193806d1b9e368403883b921fe07ec5e08c4723b21a6c02e861f0cba073c0028dd10a4a132421040718d2200540318539003a015400d803901f60b7c17282d902c245dc2d0818701160422036c0150066018c193825f0a72007402a806d007203ec16f82d902c21a6c8bb82bb030e0704056406d806604c400a8063064e097c00e805f077243fc6238881018a286c4a380f90f210076019806900c600541fd801d00da14e487f825f03f61a4434e8c470d3601740e780bf061613240cd89b319cd01b6031803300d20fec00e8071002a0c9c098825f10760b7c0368a3714262524050807c80db0054193806308d62f9c10086850d763ac408982b513be06c403982b300da22040a9407d946e252407c8ec3108228e42d6840301c6) (ReplayFast.packedGroup 6 0x7400f82a100060314020cbe9008230da023c015003a007c2d380090242178c608402f803a40ca003c05f003a007c150833d001e001c84f80c4803f0124017804705fa0054001801d080647cc34d869d00ba13dc92382f714160d2400f8c368093011c00a801b000614ec00e91f30d361a7402e924717d20bdc2c880bd00d9011e00a801b0a76177c00e91f30b3a01b2017c03b0d3a007414e9015002a006c8548997000614ec2d08ce500da02f417b4003803a000c0c580470d3a025a001c01d07e6000a00fc5070081000e13c8063218200bc29d833d003a3a7c968801f00121d641eb8015000602544b58649063a250200fc01d1256010413c8063005e24ac17e801d1d3e005400d833d0006007c33a803d0a7605241588994803f007c00e80990315011e13d8cfd050235ca017c25d003600742f1804704da00ba023c01d04ba1b0c2d3801d031643049688e9f0106312c1e680da805f177c13c84b6805700540158d850132011c2c78d870092006c0158d85003a0ddc17e8f0d195235dc1dd8eb3005e14c46c1818f08aa1d1c3cc804f0c7624946c3801d1ae600ac6c2801b0092011c17e8d770a623c347598d8308aa163c1dd8377195200bc0c787470f32013c3238d810e961b8c6be8d75053e3a7c0528d65013e13da023c049008d013e299801d0c16140c2f28e9f10ca0cb2024c02b0bc63612023c02b1b0a35f400e8047053e3a7c5f48ce5186e3acc09f838306fe3f5438840479afa35ec6c3802b1b0a14cc3508d83077e0124041801321fe22d46bb8c651aca0fac29884550252011a024cd7d0d42360c0158d85009e361c00e807707ca32a418e8049003a35cc67d91f300f2064c67540779afa35ec3508d83077e35dc1f48455063a14c400d802b1b0a14cc2d0832d0bca00746b9833f0e8e1e6430586110c8e01e41718d80809f35f46bd801b00563614299801d0a3215242a685470a960b042e488ab1af223d41038d83053e0fb41df8b050073169c5f4402b803a35cc2ad802b007216842d4804f1aee0f5c6be80150036020403b88a71b0e01fc28c86450d2e26542a788f480ef00e40278d771afa0f5c00e8eb31b0616a42d0802b0ab635cc00d80770102361c03f8645132a0c7418d806f09e201e46c0892b007a3b141bc8148810300e40278d7707ca32a46be83d70056017434e80811aea02a449e8233080613dc6b2404f809e021e34e80ba809f005400d852f003a00e47598d830b5216840278d731b0e01fc32284550d2e0cfc3a387450f321e743058347054e0a346a7407f85c2156c6c3829f1d3e229c867404d802a007433a858a8073013c0418d77005600746be8015007232a403f80010102361c0438e9f0d42360c22a804c810f117406340818d361a746c181971ae901fe00e8d73012601741818079141500e600a804f010635dc00e8d73007202fc6c380930c8a085c67d404f805635f40278ca907960f046bb82fd1af5013e1dd801d1ae6005401c80bf1b0e024c1818103141500ae6be85a704ba006c2e7855b003a35cc0278d83010e35dc1e485df00fe015463281e5042600ac52a888d072214fc207407f809e360c2788d80809f169c0278d770a76020c04083531951013e12e801d1ae6013c1de83cb1af632a419b857d00fd013e19e85a704ba006c2ad801d1ae6177c04680551b02192c053820f1a9e013c1b383df168d029e02a8d81003a295403087d5108d02362e7801d1ae631941098c2f0e8a1e7434d85010c8a361a043c08301020efc65483d91af502061dd825d003614ec00e8d730bc635f46c2826d079a360c7e9807fa3da1a6c67d89e31b0d01e600e818b04f61a746ba40698c120132023c02b068900a608a85d6804702ec6d7892b000736bc0018069005205840b283950aae0a5c2609005004500a66d7800f000601a4023838706f201e401490b51baa36446dd8dd3196a191416140339ad600cc6c885e91b76374c6e18645065e15042968589046d01e624d829b0a7a07a4163803d01fa41540498159026e3c2c088820a808f1a746d7800f008e01a600e86f307120162021c91525aa1032001c00f1b5e000c0218489003e0074023c6750185010e2ee829b0a7a0bfc0318043003a3642021c489059235646be8dcd055215146dd804186fa0162001cdaf001e000c6ac892b1b9e007400f838706f236446ea8dd318de14f414d870105fe150c6e68d7d0bd6043415490070e1a1cb413582e71b760cbc02181e3008232d4023807f010235ac7b18dc280830bc477f4003803a000a01bc03d014d000e6d7803d00d236bc00780031afa364400f8dd304fe191403782e91ab209fc8c040039b5e003c00f82791b22374c6ac8d7d0c8a000c15482d2803f0074024400f803e36bc00e800e8047069c3b9400f809203b401e89050686164c027801502c6024c03c80d9015a00dc007829500823a9c12582450786279404388531102019c3f383a6801f013c049815502c600542f881ef00be19d469b80b9193a008c04684a311022af4054896503b63cc43728f270482003c54440ad809224141a1809302c602b40e784c1049623c42aa80411d7a1732056c049120a00f41a1804f0126164c07683c3021e061442d89050686058c02780d905360a4c69b84ed1b9e37346dd8d7d01ee3752024d09f0de6016201bc0ad00c5))) (q (q (ReplayFast.packedGroup 6 0x443508697000600042d0805b0d6e1e9418e82e307d209dc00b801980aa469a00bccb50d6e000c00e8d911baa37446ac853108aa38d43a187450e561e741468dd3035600cc11d85e50eda1eec6dd863b06fe05fa008c5a90001002e144813f02d21a8a004c001003a021c00380031d6616a438f80090cfe00c4342818904ea002c00c87f103fe0b72004c0870d45001e003801d00120044300802d002e1a7475340178026000c24480168023001c00e86c300261224001801b005e04ec57d4007800e000c0084017802a04c2003c0870026001c1c5801d1b2200ac6ea8d5904ce374a00aca390276009a003c01d000e469c361855b002612240018a390262009c2d98338800f001c1c88355003a022c00186c3147204c40298026800f0cf401180068027005400985330006007416e801724d2184c03340178006007462f40158026000c2c080130012021c00e80428027007c00e80590002005400182fd010e004c00e80c507b6005c01092d100560ac413f8db91bc211240264021810e007433a8020802f021c009801d018a19d46c9801d1b16366422780031b2e190c02b40158002021c00e801300060314201800f04323a7c0c5808506ad004e009801522ee09bc00e8eb30d75005608b8113003a05b2009c0130002000c00e8f07028e05b403a811305ba057436c8011037d004e00e80590013000c05d800100aa007434b80490d3a00240858d371d6601bc07f80cf002a32d2004c01f01761a5c00085a10b5241dc2e58051008d000600980550026000c00b883b21a601cc0008533070a3c34018806d009602d2000c0870026005c24d80170006107c18e8003002e017420f8013001201cc00e831b004a0004030804f05a227f40348d98804b000c039801d019200ec65a4017803a01140018041196a007496b8286802701cc0438003003a01640098675004a32d41588016804b021c00e800300b2004c33a92d7056200060318001156e02740124073803a011696b84c4802b0114557400d802a0032002c015000901c600a8b0e80970054025406f84fa01f2036c27d02a101ae00a832a80cf00540334063802a028a030c015016d017e00a924680bb0054111405b84fa0f8a02bc0150b15013e00a830a809309f40c8404784fa0742022c0150201010600a884e807f0054545403d802a192201dc01514d100e613e88d2806709f43f4403184fa1482017c01512d9009e00a8948804b00544c5401f80060b7200dc073004e27b426d801d003600945ad80151302007c8788fd116722ab42e385d516022ca47f990191619009e444801a803f007c00d81310596171c5944025893218ac03d401f9fa22c0200dc08913da2d8c00e807307ba1e1c37c83291fa20c4c58082651671005e00a9048801f000c00a801e8007178c01280170122009401385390bc6169c00b9257004e14e412e801b0bbe124c2ce800f002e1a6c01285a70d22234c216808f0005009e01780270bc6169c00b8031173e0942018c5e3004a005c048402f8bc600942d38017072a00241c840278bc6009400b853b012100962d3800f002e0974012818c801f169c00b800f2582009600e80de801f003c12e85a700ba02fc02b80250bc6003c2d38539002e495a007c00f04ba169c04480be801f00942f1801d0cea34dc00b825d001e0e3455789830b4e19345a3400f804a178c00e86751a6e0cf40078060804b015400e8025067a01642d380830012003c07c869b1ba100962f1801d120a007402c8489002e0e4412e80270b4e286452a80f9014209642fa4017802e097400d801d0b46169c2ce8263004a16fc01781e500b62d6446f402f80aa005a012c0170b4e098c00e802500aa0792012c0170b4622e45ac86b480430ac403740178176007402c80510d2e153c34e86a1177609742d38121002e177c012806b004200fc0ce81a0804b097400d82291155000e1c390b5002a000c2f1801d0b4e020c004869b008a253a00fc003109e00c41eb8fec800700741af8003186e0de429d8003186e430c03840038006007c1f0800d070e0034324801d14de02ec2f8869d0daa0ae422581b2801b1acc35b801d161e09344ee4003803e168400d853b00063f440364003801a007c05d8349012605bc18d8002801b007c1f082fd004a00bc00687110c9201c4044801d02f644244a0881714dd003617e802f0e221924012801f0b420f8485a801b0a7600741be8387122200cc02e8303001900ce324801b127a4bc47f485fd06320e840738032805f00740178387203500ce34e80b0803f007445a81210645000e0038063003e005400d803d000614ec019800906f20f5c0a480388067001c29d8fd3003e007400a80030b4e010200fc92b000f0054012803b000e265c00e801f0542000c29d801b011200cc2d08ce5114e01bc195889e800b25dc47d80048067009480a4007803e001c00485a7004a005400e82a10006339485489970066072c17b4033a1521aec06b8008800f00542f18025003a007c150800319ca001c0b84025803a0d7c02382fd002a006c00e801f0542000c29d833d009200241bc85a1012a229c5f4800f004a375412f804f01560924019404f802a011c0248387003e025400e82a10012000c5f4801b0a7616844538025067a003c03782fd1f161f2c1898a3303e628ea024c047002a) (ReplayFast.packedGroup 3 0x4400e818b000a003c0098003007a10f404d8029023a093c450401180260e2c00e919e801b000c002810b001e0242005c6970006042c00085a10b5200741bf83810a9e003416e8071007209146994009803a3a7a003c007003a3acc043800a800f000c002801d1d66003c34e80c11e4a10f401e400580120c740038009002e00042d080110d421a5c34e801300060074002805f007e0b8c6d7805b23961adc3d280151ba236442b98dd5006a01946e985e50065005600e8018800b005c65a806b0026126c0018cb5000a002434b80130912000c00e80551462241400a4017800e002434e801d10b2008c00980370226)) (q (ReplayFast.packedGroup 1 0xb7483b85d90455001e0018094800b3f4400280030432021c0038013003a00240c581af003a001c001800502160004759800f07d20024009800b001a) (ReplayFast.packedGroup 0 0x2ec002869d000e00042d485a1003a3acc00186bb01c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27623 : (runProg 6 (evenMask 217) (s27623,get4 s27623 0) p27623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h76 h82 h84 h86 h88 h96 h104 h106 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z5167,Z962,Z962⟩,⟨(R Z2025 u104 104),Z6312,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z7388,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R Z4296 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,(R Z5310 u84 84),Z1294,Z1294⟩,⟨Z2237,(R Z6822 u104 104),Z2237,Z2237⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7823 u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4600,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1497 u95 95),(R Z5548 u36 36),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2509 49),(R (R Z7043 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u79 Z648 79),(R Z4865 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1853,(R Z5820 u106 106),Z1853,Z1853⟩,⟨(R Z2698 u84 84),(R (R Z7222 u18 18) u82 82),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,(R (R Z5202 u84 84) u86 86),Z1048,Z1048⟩,⟨Z2096,Z6548,Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z7648,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z263,Z4360,Z263,Z263⟩,⟨(R Z1338 u82 82),(R Z5350 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2300,Z6896,Z2300,Z2300⟩,(R u126 (R u118 Z3223 118) 126)⟩,⟨⟨Z455,(R Z4662 u106 106),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5584,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z7117,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3533⟩,⟨⟨Z696,Z4901,Z696,Z696⟩,⟨Z1892,(R (R Z5961 u18 18) u82 82),Z1892,Z1892⟩,⟨(R u126 (R u118 Z2787 118) 126),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3797⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u84 84) u86 86),Z88,Z88⟩,⟨(R Z1154 u24 24),(R Z5232 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R Z6640 u104 104),Z2143,Z2143⟩,⟨Z3082,(R Z7717 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z298 u86 86),Z4416,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1389 u95 95),(R (R Z5398 u86 86) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2341,Z6921,Z2341,Z2341⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z531 15),Z4763,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1734 u36 36),(R (R Z5754 u36 36) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2597 49),Z7160,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u15 Z727 15),(R (R Z5078 u36 36) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R (R Z6104 u18 18) u82 82),Z1928,Z1928⟩,⟨(R u127 Z2841 127),(R (R Z7262 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩⟩,⟨⟨⟨Z147,(R Z4245 u84 84),Z147,Z147⟩,⟨Z1235,(R Z5277 u84 84),Z1235,Z1235⟩,⟨Z2159,(R (R Z6748 u18 18) u82 82),Z2159,Z2159⟩,⟨Z3106,Z7756,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z344 79),Z4492,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1433 96),(R Z5481 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2382 126),(R Z7009 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3375⟩,⟨⟨(R u76 Z605 76),(R (R Z4792 u86 86) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1789 u36 36),(R Z5781 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,(R (R Z7185 u18 18) u82 82),Z2665,Z2665⟩,Z3682⟩,⟨⟨Z811,Z5118,Z811,Z811⟩,⟨(R u118 Z1967 118),(R (R Z6192 u18 18) u82 82),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u88 Z2892 88),(R (R Z7286 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z3946 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5175 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 Z2032 48),Z6420,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2981,(R Z7469 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z226 65),(R Z4308 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R Z5325 u86 86),Z1301,Z1301⟩,⟨Z2242,(R Z6856 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z7831 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4616,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1506,Z5554,Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R (R Z7048 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3467⟩,⟨⟨(R u79 Z659 79),Z4873,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1860,(R Z5838 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2719 49),(R (R Z7227 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R (R Z5212 u36 36) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2122,(R Z6576 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z7670 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z272,Z4374,Z272,Z272⟩,⟨Z1343,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1343,Z1343⟩,⟨Z2304,(R (R Z6904 u18 18) u82 82),Z2304,Z2304⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z483 u12 12),Z4684,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z5614 u36 36),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R u113 Z2539 113),Z7127,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3553⟩,⟨⟨Z704,(R Z5061 u84 84),Z704,Z704⟩,⟨Z1899,Z6008,Z1899,Z1899⟩,⟨(R u126 (R u118 Z2796 118) 126),(R (R Z7245 u18 18) u82 82),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4204 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5244 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2147,Z6672,Z2147,Z2147⟩,⟨Z3088,Z7723,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z308 15),Z4440,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,(R Z5406 u86 86),Z1394,Z1394⟩,⟨Z2345,Z6967,Z2345,Z2345⟩,Z3320⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4770 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1751,(R (R Z5761 u36 36) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2622 113),Z7166,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R u15 Z735 15),(R Z5082 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1935,Z6132,Z1935,Z1935⟩,⟨(R u127 Z2850 127),(R (R Z7269 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4258 u86 86),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1260,(R Z5282 u84 84),Z1260,Z1260⟩,⟨Z2203,(R (R Z6753 u18 18) u82 82),Z2203,Z2203⟩,⟨Z3113,Z7765,Z3113,Z3113⟩⟩,⟨⟨Z357,Z4506,Z357,Z357⟩,⟨Z1452,(R Z5511 u36 36),Z1452,Z1452⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7019 u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3395⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4813,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨(R Z2672 u36 36),(R (R Z7191 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5149 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1972 u104 104),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),Z7296,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4125 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R Z5193 u84 84) u86 86),Z980,Z980⟩,⟨(R u48 Z2039 48),Z6460,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2990 u62 62),(R Z7581 u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,(R Z5331 u86 86),Z1318,Z1318⟩,⟨(R u48 Z2254 48),(R Z6865 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7845,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4632,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1529 96),Z5563,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2527 113),Z7058,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3506⟩,⟨⟨Z688,Z4878,Z688,Z688⟩,⟨(R Z1867 u104 104),(R Z5850 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z5222 u84 84),Z1075,Z1075⟩,⟨(R Z2134 u106 106),Z6600,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7677,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z284,Z4390,Z284,Z284⟩,⟨Z1369,(R Z5382 u86 86),Z1369,Z1369⟩,⟨(R Z2318 u47 47),(R (R Z6908 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z496 76),Z4724,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5636 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z7136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3572⟩,⟨⟨Z715,(R (R Z5066 u84 84) u106 106),Z715,Z715⟩,⟨Z1918,Z6032,Z1918,Z1918⟩,⟨(R u63 Z2811 63),(R (R Z7251 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4218 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R Z5255 u84 84),Z1171,Z1171⟩,⟨Z2151,(R (R Z6714 u18 18) u82 82),Z2151,Z2151⟩,⟨Z3094,Z7744,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4460,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨(R u48 Z2350 48),Z6979,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3326⟩,⟨⟨(R u79 Z556 79),(R (R Z4777 u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1762 u106 106),(R (R Z5768 u36 36) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),Z5093,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1948 u54 54),Z6148,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2880 u54 54),(R (R (R Z7274 u18 18) u82 82) u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4268 u86 86),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1283,(R (R Z5292 u84 84) u106 106),Z1283,Z1283⟩,⟨(R Z2214 u47 47),(R (R Z6758 u18 18) u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3120 u128 128),(R Z7798 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4564 u36 36) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1480,Z5519,Z1480,Z1480⟩,⟨(R u48 Z2465 48),Z7026,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3415⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4818,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1813,(R Z5799 u106 106),Z1813,Z1813⟩,⟨Z2681,(R (R Z7199 u18 18) u82 82),Z2681,Z2681⟩,Z3716⟩,⟨⟨Z922,Z5157,Z922,Z922⟩,⟨Z1984,(R (R Z6224 u18 18) u82 82),Z1984,Z1984⟩,⟨(R u113 Z2946 113),Z7338,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4132,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u48 Z2050 48),Z6476,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u126 Z3002 126),Z7622,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z247,(R Z4344 u106 106),Z247,Z247⟩,⟨Z1330,(R Z5335 u86 86),Z1330,Z1330⟩,⟨(R u76 Z2278 76),(R (R Z6884 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3213 126)⟩,⟨⟨(R u65 Z447 65),(R Z4649 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1538 96),(R Z5569 u106 106),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2531 113),Z7106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521⟩,⟨⟨Z692,(R Z4884 u106 106),Z692,Z692⟩,⟨Z1871,(R (R Z5886 u18 18) u82 82),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5227 u84 84),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z2139,Z6616,Z2139,Z2139⟩,⟨Z3068,Z7696,Z3068,Z3068⟩⟩,⟨⟨(R Z294 u86 86),Z4404,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1376,(R Z5391 u86 86),Z1376,Z1376⟩,⟨Z2330,(R (R Z6913 u18 18) u82 82),Z2330,Z2330⟩,(R u127 Z3258 127)⟩,⟨⟨Z512,(R Z4758 u36 36),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5669 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7155 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3581⟩,⟨⟨(R Z720 u80 80),(R Z5073 u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1923,Z6072,Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R Z7256 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4226 u84 84) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2155,(R (R Z6731 u18 18) u82 82),Z2155,Z2155⟩,⟨Z3099,(R Z7751 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z335 79),Z4478,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5447 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u48 Z2359 48),(R Z6994 u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3352⟩,⟨⟨(R u76 Z595 76),(R Z4785 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1783,(R Z5774 u36 36),Z1783,Z1783⟩,⟨Z2645,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2645,Z2645⟩,Z3668⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5108 u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1957,(R (R Z6172 u18 18) u82 82),Z1957,Z1957⟩,⟨(R Z2884 u24 24),(R (R Z7279 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3885⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4282 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1288,(R Z5300 u84 84),Z1288,Z1288⟩,⟨Z2224,(R (R Z6763 u18 18) u82 82),Z2224,Z2224⟩,⟨(R u63 Z3136 63),Z7808,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z380,(R Z4580 u36 36),Z380,Z380⟩,⟨Z1493,(R Z5542 u36 36),Z1493,Z1493⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z7037 u18 18) u82 82),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3452⟩,⟨⟨(R u15 Z634 15),Z4824,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨Z2694,(R (R Z7218 u18 18) u82 82),Z2694,Z2694⟩,Z3725⟩,⟨⟨Z940,Z5162,Z940,Z940⟩,⟨(R Z2002 u47 47),Z6272,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2955 113),Z7374,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4012 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z5169,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2027 u104 104),Z6328,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2969,Z7411,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z213 1),(R Z4302 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,(R Z5313 u86 86),Z1295,Z1295⟩,⟨Z2238,Z6826,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7824 u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨(R Z1499 u95 95),(R Z5549 u36 36),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2511 49),(R (R Z7045 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3463⟩,⟨⟨(R u79 Z656 79),(R Z4866 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1854,(R Z5821 u106 106),Z1854,Z1854⟩,⟨(R Z2699 u84 84),(R (R Z7223 u18 18) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5205 u84 84) u86 86),Z1063,Z1063⟩,⟨Z2102,Z6552,Z2102,Z2102⟩,⟨(R u63 Z3025 63),Z7651,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z267,Z4362,Z267,Z267⟩,⟨(R Z1339 u82 82),(R Z5360 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2301,Z6900,Z2301,Z2301⟩,(R (R u126 Z3226 126) u128 128)⟩,⟨⟨Z459,(R Z4664 u106 106),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5591 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z7118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨Z697,(R (R Z5057 u84 84) u86 86),Z697,Z697⟩,⟨Z1893,(R (R Z5964 u18 18) u82 82),Z1893,Z1893⟩,⟨(R u126 (R u118 Z2790 118) 126),(R (R Z7242 u18 18) u82 82),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4194 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R Z5233 u84 84),Z1155,Z1155⟩,⟨Z2144,(R Z6652 u104 104),Z2144,Z2144⟩,⟨Z3085,Z7718,Z3085,Z3085⟩⟩,⟨⟨(R Z299 u86 86),Z4422,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1390 u95 95),(R (R Z5400 u86 86) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2342,Z6928,Z2342,Z2342⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4765,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1735 u36 36),(R Z5756 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2598 49),Z7162,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨(R u15 Z728 15),(R Z5079 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,Z6108,Z1929,Z1929⟩,⟨(R u127 Z2846 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4246 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1236,(R (R Z5278 u84 84) u106 106),Z1236,Z1236⟩,⟨Z2189,(R (R Z6749 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3107,Z7758,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z346 79),Z4496,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1436 76),(R Z5488 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2383,Z7011,Z2383,Z2383⟩,Z3380⟩,⟨⟨(R u76 Z606 76),(R Z4796 u86 86),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1796,(R Z5786 u36 36),Z1796,Z1796⟩,⟨(R Z2668 u36 36),(R (R Z7187 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1968,(R (R Z6196 u18 18) u82 82),Z1968,Z1968⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z7287 u18 18) u82 82),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5176 u106 106),Z969,Z969⟩,⟨Z2033,(R Z6424 u104 104),Z2033,Z2033⟩,⟨(R Z2986 u62 62),(R Z7470 u104 104),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4314,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z5327 u86 86),Z1304,Z1304⟩,⟨(R u48 Z2243 48),Z6857,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3164 127),Z7833,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4622 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1508,Z5556,Z1508,Z1508⟩,⟨(R u49 Z2524 49),(R (R Z7049 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),Z4874,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1864,(R Z5840 u106 106),Z1864,Z1864⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7228 u18 18) u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4155,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),(R Z5214 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),Z6580,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7672 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z275,Z4376,Z275,Z275⟩,⟨Z1363,(R (R Z5376 u36 36) u86 86),Z1363,Z1363⟩,⟨Z2305,(R (R Z6905 u18 18) u82 82),Z2305,Z2305⟩,(R u63 Z3238 63)⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨Z1659,(R Z5618 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z7131,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3557⟩,⟨⟨Z705,(R (R Z5063 u36 36) u84 84),Z705,Z705⟩,⟨Z1901,Z6012,Z1901,Z1901⟩,⟨(R u118 (R Z2802 u86 86) 118),(R (R Z7247 u18 18) u82 82),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4206 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R (R Z5248 u36 36) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2148,Z6676,Z2148,Z2148⟩,⟨Z3091,Z7726,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z309 15),(R Z4444 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1396,(R Z5409 u86 86),Z1396,Z1396⟩,⟨Z2347,Z6972,Z2347,Z2347⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R (R Z4774 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1759 u106 106),(R Z5763 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2623 113),Z7169,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5083 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1937,Z6136,Z1937,Z1937⟩,⟨(R u127 Z2852 127),(R (R Z7271 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4260 u86 86),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1261,(R Z5283 u84 84),Z1261,Z1261⟩,⟨Z2204,(R (R Z6755 u18 18) u82 82),Z2204,Z2204⟩,⟨Z3117,Z7783,Z3117,Z3117⟩⟩,⟨⟨Z366,(R Z4554 u36 36),Z366,Z366⟩,⟨Z1470,Z5512,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7021 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4814,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1808,Z5794,Z1808,Z1808⟩,⟨(R Z2673 u36 36),(R (R (R Z7195 u18 18) u82 82) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5152 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R (R Z6212 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7320,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3988 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4126 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5194 u84 84) u86 86),Z990,Z990⟩,⟨Z2040,Z6464,Z2040,Z2040⟩,⟨(R Z2991 u62 62),Z7596,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4332 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1320,(R Z5332 u86 86),Z1320,Z1320⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6866 u104 104),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u65 Z440 65),Z4638,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5564,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u113 Z2528 113),Z7062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3508⟩,⟨⟨Z689,Z4880,Z689,Z689⟩,⟨Z1868,Z5855,Z1868,Z1868⟩,⟨(R u113 Z2738 113),(R (R Z7233 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1084,(R Z5223 u84 84),Z1084,Z1084⟩,⟨Z2135,(R Z6604 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7686,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z286,Z4392,Z286,Z286⟩,⟨Z1370,(R (R Z5383 u86 86) u106 106),Z1370,Z1370⟩,⟨(R Z2319 u47 47),(R (R Z6909 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z497 76),(R Z4751 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5640,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7152 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3575⟩,⟨⟨Z716,(R Z5068 u84 84),Z716,Z716⟩,⟨Z1919,(R (R Z6036 u18 18) u82 82),Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R (R Z7252 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4220 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R Z5256 u84 84),Z1174,Z1174⟩,⟨Z2152,Z6719,Z2152,Z2152⟩,⟨Z3095,(R Z7748 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z328 79),Z4462,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1418 u12 12),(R Z5424 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 Z2352 48),(R Z6985 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3328⟩,⟨⟨(R u79 Z557 79),(R Z4778 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1763 u106 106),(R (R Z5769 u36 36) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨(R u79 Z751 79),(R Z5095 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1950 u54 54),Z6152,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7275 u18 18) u82 82) u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4274 u36 36) u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1285,(R (R Z5293 u84 84) u106 106),Z1285,Z1285⟩,⟨Z2217,(R (R Z6759 u18 18) u82 82),Z2217,Z2217⟩,⟨(R Z3122 u128 128),(R Z7799 u104 104),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4565 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1481,(R Z5522 u36 36),Z1481,Z1481⟩,⟨(R u48 Z2468 48),Z7027,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3418⟩,⟨⟨Z618,(R Z4819 u106 106),Z618,Z618⟩,⟨Z1814,(R Z5800 u106 106),Z1814,Z1814⟩,⟨Z2684,(R (R Z7215 u18 18) u82 82),Z2684,Z2684⟩,Z3718⟩,⟨⟨Z924,(R Z5158 u106 106),Z924,Z924⟩,⟨Z1990,(R (R Z6232 u18 18) u82 82),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z7340,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5199 u84 84) u86 86),Z1023,Z1023⟩,⟨Z2083,Z6496,Z2083,Z2083⟩,⟨(R u126 Z3004 126),Z7640,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z249,Z4348,Z249,Z249⟩,⟨Z1333,(R Z5337 u86 86),Z1333,Z1333⟩,⟨(R u76 Z2288 76),Z6891,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 (R u118 Z3220 118) 126)⟩,⟨⟨(R u65 Z449 65),(R Z4652 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5570 u106 106),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u113 Z2532 113),Z7108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3524⟩,⟨⟨Z693,(R Z4886 u106 106),Z693,Z693⟩,⟨Z1873,Z5922,Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5228 u84 84) u106 106),Z1129,Z1129⟩,⟨Z2140,Z6628,Z2140,Z2140⟩,⟨Z3071,(R Z7713 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z295,Z4410,Z295,Z295⟩,⟨Z1382,(R Z5394 u86 86),Z1382,Z1382⟩,⟨Z2338,(R (R Z6914 u18 18) u82 82),Z2338,Z2338⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4759,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7157 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3589⟩,⟨⟨(R Z721 u80 80),(R Z5074 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1924,(R Z6076 u104 104),Z1924,Z1924⟩,⟨(R u127 Z2834 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4232 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R (R Z5272 u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2156,Z6738,Z2156,Z2156⟩,⟨Z3100,(R Z7753 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z340 79),Z4480,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1427 96),(R Z5464 u36 36),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2361 48),Z6995,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3357⟩,⟨⟨(R u76 Z599 76),(R (R Z4789 u36 36) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1786 u36 36),(R Z5776 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R (R Z7182 u18 18) u82 82),Z2647,Z2647⟩,Z3672⟩,⟨⟨(R u15 Z760 15),Z5110,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u118 Z1958 118),(R (R Z6176 u18 18) u82 82),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z7282 u18 18) u82 82),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3914⟩⟩,⟨⟨⟨Z194,(R Z4284 u86 86),Z194,Z194⟩,⟨Z1289,(R Z5301 u84 84),Z1289,Z1289⟩,⟨Z2229,Z6767,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z7818 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4592,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1494 u95 95),(R Z5543 u36 36),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z7040 u18 18) u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3455⟩,⟨⟨(R u79 Z645 79),(R Z4859 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1847,Z5814,Z1847,Z1847⟩,⟨(R Z2695 u84 84),(R (R Z7219 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3729⟩,⟨⟨Z941,Z5163,Z941,Z941⟩,⟨Z2015,Z6276,Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z7380 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4032,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z5172 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2028 u104 104),Z6412,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2979,Z7412,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4304 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,(R (R Z5320 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2240,Z6842,Z2240,Z2240⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7826 u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4610,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z5551,Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3464⟩,⟨⟨(R u79 Z657 79),Z4868,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1858,Z5826,Z1858,Z1858⟩,⟨(R u49 Z2712 49),(R (R Z7224 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3758⟩⟩,⟨⟨⟨Z35,(R Z4152 u36 36),Z35,Z35⟩,⟨Z1064,(R (R Z5206 u84 84) u86 86),Z1064,Z1064⟩,⟨Z2107,Z6568,Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z7668 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z269,Z4364,Z269,Z269⟩,⟨(R Z1340 u82 82),(R (R Z5373 u36 36) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2302,(R (R Z6901 u18 18) u82 82),Z2302,Z2302⟩,(R u63 Z3232 63)⟩,⟨⟨Z478,(R Z4668 u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5608 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z7121 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3539⟩,⟨⟨Z702,(R Z5058 u84 84),Z702,Z702⟩,⟨Z1894,Z6000,Z1894,Z1894⟩,⟨(R u118 Z2791 118),(R (R Z7243 u18 18) u82 82),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4198 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),(R (R Z5237 u36 36) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,⟨Z3086,Z7719,Z3086,Z3086⟩⟩,⟨⟨Z300,(R Z4432 u36 36),Z300,Z300⟩,⟨(R Z1392 u95 95),(R (R Z5401 u86 86) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2343,Z6941,Z2343,Z2343⟩,Z3318⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4766,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1736 u36 36),(R Z5758 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z7163,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨(R u15 Z731 15),(R Z5080 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z7266 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3862⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4254 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1238,(R Z5279 u84 84),Z1238,Z1238⟩,⟨Z2191,(R (R Z6751 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3111,Z7759,Z3111,Z3111⟩⟩,⟨⟨Z349,Z4502,Z349,Z349⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5489 u106 106),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2384 126),Z7012,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3392⟩,⟨⟨(R u76 Z607 76),(R Z4797 u86 86),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1797,(R Z5789 u106 106),Z1797,Z1797⟩,⟨(R Z2670 u36 36),(R (R Z7189 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 Z1969 118),(R (R Z6200 u18 18) u82 82),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2912,(R (R Z7289 u18 18) u82 82),Z2912,Z2912⟩,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,Z5184,Z978,Z978⟩,⟨Z2034,Z6428,Z2034,Z2034⟩,⟨(R Z2988 u62 62),Z7475,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z5328 u86 86),Z1307,Z1307⟩,⟨Z2245,(R Z6863 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3165 127),Z7836,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4624 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1517,Z5557,Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3503⟩,⟨⟨Z669,(R Z4876 u106 106),Z669,Z669⟩,⟨(R Z1865 u104 104),(R Z5844 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7229 u18 18) u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4156,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z5215 u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),Z6584,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z7673,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z277,(R Z4384 u36 36),Z277,Z277⟩,⟨Z1364,(R (R Z5379 u36 36) u86 86),Z1364,Z1364⟩,⟨Z2313,(R (R Z6906 u18 18) u82 82),Z2313,Z2313⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z486 76),Z4700,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5632 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z7132,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3559⟩,⟨⟨Z706,(R Z5064 u84 84),Z706,Z706⟩,⟨Z1905,Z6016,Z1905,Z1905⟩,⟨Z2806,(R (R Z7249 u18 18) u82 82),Z2806,Z2806⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4214 u36 36) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z5249 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2149,Z6688,Z2149,Z2149⟩,⟨Z3092,Z7729,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z315 15),Z4448,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1398,(R Z5415 u86 86),Z1398,Z1398⟩,⟨Z2348,(R Z6975 u104 104),Z2348,Z2348⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R Z4775 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1760 u106 106),(R Z5765 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R Z5085 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1939,Z6140,Z1939,Z1939⟩,⟨Z2855,(R (R (R Z7272 u18 18) u82 82) u104 104),Z2855,Z2855⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4262 u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1262,(R (R Z5285 u84 84) u106 106),Z1262,Z1262⟩,⟨(R Z2210 u47 47),(R (R Z6756 u18 18) u82 82),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3118 u128 128),Z7787,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z368,(R Z4556 u36 36),Z368,Z368⟩,⟨Z1471,(R Z5514 u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7022,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3399⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4816 u36 36),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1809,(R Z5796 u106 106),Z1809,Z1809⟩,⟨Z2678,(R (R Z7197 u18 18) u82 82),Z2678,Z2678⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5154 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R (R Z6216 u18 18) u82 82),Z1978,Z1978⟩,⟨(R u113 Z2940 113),Z7321,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4127 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5195 u84 84) u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u48 Z2044 48),(R Z6468 u104 104),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z2992 126),(R Z7613 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,(R (R Z5333 u86 86) u106 106),Z1324,Z1324⟩,⟨Z2276,Z6870,Z2276,Z2276⟩,(R u126 (R u118 Z3211 118) 126)⟩,⟨⟨(R u65 Z441 65),Z4640,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u126 Z1533 126),(R Z5566 u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2529 113),Z7067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3512⟩,⟨⟨Z690,Z4881,Z690,Z690⟩,⟨(R Z1869 u104 104),Z5860,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4168,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5225 u36 36) u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2137,Z6608,Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z7692,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z288,(R Z4396 u106 106),Z288,Z288⟩,⟨Z1371,(R Z5387 u86 86),Z1371,Z1371⟩,⟨Z2326,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2326,Z2326⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z499 76),(R Z4752 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5650,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R Z7153 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3577⟩,⟨⟨(R Z718 u80 80),(R Z5070 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1920,Z6056,Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R (R Z7253 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4222 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1181 u95 95),(R (R Z5268 u36 36) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2153,(R Z6724 u104 104),Z2153,Z2153⟩,⟨Z3096,(R Z7749 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u96 Z1421 96),Z5429,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2353,Z6987,Z2353,Z2353⟩,Z3335⟩,⟨⟨(R u76 Z593 76),(R Z4781 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1765,(R (R Z5771 u36 36) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨(R u79 Z753 79),(R Z5105 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1955,Z6156,Z1955,Z1955⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R (R Z7277 u18 18) u82 82) u104 104),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4276 u36 36) u86 86),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1286,(R (R Z5295 u84 84) u106 106),Z1286,Z1286⟩,⟨Z2218,(R (R Z6760 u18 18) u82 82),Z2218,Z2218⟩,⟨(R Z3123 u128 128),(R Z7802 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4568 u36 36),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1490,(R Z5525 u106 106),Z1490,Z1490⟩,⟨(R u48 Z2469 48),Z7031,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3420⟩,⟨⟨(R u15 Z621 15),Z4821,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,Z5804,Z1815,Z1815⟩,⟨Z2687,(R (R Z7216 u18 18) u82 82),Z2687,Z2687⟩,Z3719⟩,⟨⟨Z925,Z5159,Z925,Z925⟩,⟨(R Z1999 u47 47),Z6244,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2952 113),Z7356,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5200 u84 84) u86 86),Z1025,Z1025⟩,⟨Z2084,Z6540,Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z7645 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z261,Z4352,Z261,Z261⟩,⟨(R Z1335 u82 82),(R Z5338 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6894 u104 104),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u126 (R u118 Z3221 118) 126)⟩,⟨⟨(R u65 Z450 65),(R Z4654 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5575,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u113 Z2533 113),Z7112,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3528⟩,⟨⟨Z694,(R Z4887 u106 106),Z694,Z694⟩,⟨Z1880,Z5956,Z1880,Z1880⟩,⟨(R u126 (R u118 Z2781 118) 126),(R (R Z7239 u18 18) u82 82),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1150 u24 24),(R Z5229 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2141,(R Z6632 u104 104),Z2141,Z2141⟩,⟨Z3073,(R Z7714 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R Z296 u86 86),Z4412,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1387,(R Z5395 u86 86),Z1387,Z1387⟩,⟨Z2339,(R (R Z6916 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z525 15),Z4760,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1712,(R Z5690 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z7158,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨(R Z723 u80 80),(R Z5075 u86 86),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R u127 Z2837 127),(R (R Z7260 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩⟩,⟨⟨⟨Z139,(R Z4242 u84 84),Z139,Z139⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5274 u36 36) u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2157,Z6742,Z2157,Z2157⟩,⟨Z3101,Z7754,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4484,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1430 76),(R (R Z5466 u36 36) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2363 48),Z6997,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3359⟩,⟨⟨(R u76 Z600 76),(R Z4790 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1787 u36 36),(R Z5777 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2656,(R (R Z7183 u18 18) u82 82),Z2656,Z2656⟩,Z3677⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5112,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1959,(R (R Z6184 u18 18) u82 82),Z1959,Z1959⟩,⟨(R u118 Z2886 118),(R (R Z7283 u18 18) u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3926⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4288 u86 86) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1291,(R Z5304 u84 84),Z1291,Z1291⟩,⟨Z2235,(R Z6772 u104 104),Z2235,Z2235⟩,⟨(R Z3149 u62 62),(R Z7819 u104 104),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4594 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1495 u95 95),(R (R Z5544 u36 36) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7041 u18 18) u82 82),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3456⟩,⟨⟨(R u79 Z646 79),(R Z4860 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1848,(R Z5817 u106 106),Z1848,Z1848⟩,⟨(R Z2696 u84 84),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3733⟩,⟨⟨Z943,(R Z5165 u106 106),Z943,Z943⟩,⟨Z2016,Z6280,Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7385,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5173 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,Z6416,Z2029,Z2029⟩,⟨Z2980,Z7440,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z225 65),(R Z4306 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1300,(R Z5324 u86 86),Z1300,Z1300⟩,⟨Z2241,Z6847,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z7829 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4612,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1505,(R Z5552 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R (R Z7047 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R u79 Z658 79),(R Z4869 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1859,Z5835,Z1859,Z1859⟩,⟨(R u49 Z2717 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4153,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z5208 u84 84),Z1065,Z1065⟩,⟨Z2108,Z6572,Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R Z7669 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z270,Z4370,Z270,Z270⟩,⟨Z1341,(R (R Z5374 u36 36) u86 86),Z1341,Z1341⟩,⟨Z2303,(R (R Z6902 u18 18) u82 82),Z2303,Z2303⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z481 u12 12),Z4676,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5610 u36 36) u106 106),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2538 113),Z7123,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨Z703,(R Z5059 u84 84),Z703,Z703⟩,⟨Z1896,(R Z6004 u104 104),Z1896,Z1896⟩,⟨(R u126 (R u118 Z2793 118) 126),(R (R Z7244 u18 18) u82 82),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4202 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1158 88),(R Z5242 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2146,Z6660,Z2146,Z2146⟩,⟨Z3087,Z7722,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z305 15),Z4436,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1393 u95 95),(R Z5405 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2344,Z6966,Z2344,Z2344⟩,Z3319⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4768 u84 84) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1737,(R Z5759 u36 36),Z1737,Z1737⟩,⟨(R u113 Z2621 113),Z7164,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u15 Z732 15),(R (R Z5081 u86 86) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,Z6128,Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R (R Z7267 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4256 u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1259,(R Z5280 u84 84),Z1259,Z1259⟩,⟨Z2198,(R (R Z6752 u18 18) u82 82),Z2198,Z2198⟩,⟨Z3112,Z7762,Z3112,Z3112⟩⟩,⟨⟨Z353,Z4504,Z353,Z353⟩,⟨Z1447,(R Z5492 u106 106),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z7018 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3393⟩,⟨⟨(R u76 Z611 76),(R Z4806 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1798,Z5790,Z1798,Z1798⟩,⟨(R Z2671 u36 36),(R (R Z7190 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5148 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u118 Z1970 118),(R (R Z6204 u18 18) u82 82),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2920 49),(R (R Z7291 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5185,Z979,Z979⟩,⟨(R u48 Z2038 48),Z6456,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2989,Z7479,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R (R Z5330 u36 36) u86 86),Z1317,Z1317⟩,⟨(R u48 Z2248 48),(R Z6864 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3166 127),Z7839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1527 96),(R Z5559 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2526 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨(R Z1866 u104 104),(R Z5845 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7230 u18 18) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z5220 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),Z6588,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7674,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z282,Z4388,Z282,Z282⟩,⟨Z1366,(R (R Z5380 u36 36) u86 86),Z1366,Z1366⟩,⟨(R Z2317 u47 47),(R (R Z6907 u18 18) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u76 Z488 76),Z4704,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5635 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z7133,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3561⟩,⟨⟨Z714,(R Z5065 u84 84),Z714,Z714⟩,⟨Z1906,Z6028,Z1906,Z1906⟩,⟨(R u63 Z2808 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4216 u36 36) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1165 88),(R (R Z5251 u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2150,Z6700,Z2150,Z2150⟩,⟨Z3093,(R Z7741 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z318 15),Z4458,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1403,(R Z5421 u36 36),Z1403,Z1403⟩,⟨(R u48 Z2349 48),Z6978,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R Z4776 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1761,(R Z5766 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩,⟨⟨(R u79 Z748 79),(R Z5086 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1942,(R Z6144 u104 104),Z1942,Z1942⟩,⟨Z2859,(R (R (R Z7273 u18 18) u82 82) u104 104),Z2859,Z2859⟩,Z3871⟩⟩,⟨⟨⟨Z174,(R Z4266 u86 86),Z174,Z174⟩,⟨Z1282,(R Z5289 u84 84),Z1282,Z1282⟩,⟨(R Z2212 u47 47),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3119 u128 128),(R Z7797 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z375,(R Z4560 u36 36),Z375,Z375⟩,⟨Z1479,Z5515,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7023,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3412⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4817,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1812,(R Z5797 u106 106),Z1812,Z1812⟩,⟨Z2679,(R (R Z7198 u18 18) u82 82),Z2679,Z2679⟩,Z3710⟩,⟨⟨Z917,(R Z5155 u36 36),Z917,Z917⟩,⟨Z1983,(R (R Z6220 u18 18) u82 82),Z1983,Z1983⟩,⟨(R u113 Z2943 113),(R Z7336 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),(R (R Z5196 u84 84) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 Z2045 48),Z6472,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u126 Z2998 126),(R Z7614 u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z244,Z4340,Z244,Z244⟩,⟨Z1326,(R Z5334 u86 86),Z1326,Z1326⟩,⟨(R u76 Z2277 76),Z6873,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 (R u118 Z3212 118) 126)⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u126 Z1536 126),(R Z5567 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2530 113),Z7101,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3515⟩,⟨⟨Z691,(R Z4883 u106 106),Z691,Z691⟩,⟨(R Z1870 u104 104),Z5882,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1099 u18 18) u24 24) u54 54),(R Z5226 u84 84),(R (R (R Z1099 u18 18) u24 24) u54 54),(R (R (R Z1099 u18 18) u24 24) u54 54)⟩,⟨Z2138,Z6612,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z7693,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z291,Z4400,Z291,Z291⟩,⟨Z1375,(R Z5388 u86 86),Z1375,Z1375⟩,⟨Z2327,(R (R Z6912 u18 18) u82 82),Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z510 u106 106),Z4754,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5663 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R Z7154 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨(R Z719 u80 80),(R Z5071 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1922,Z6064,Z1922,Z1922⟩,⟨(R u63 Z2821 63),(R (R Z7254 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4224 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5269 u36 36) u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2154,Z6727,Z2154,Z2154⟩,⟨Z3097,(R Z7750 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z334 79),(R Z4476 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u76 Z1423 76),(R Z5436 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2355,Z6993,Z2355,Z2355⟩,Z3351⟩,⟨⟨(R u76 Z594 76),(R Z4782 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1782,(R (R Z5772 u36 36) u106 106),Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),Z5106,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u118 Z1956 118),Z6168,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z7278 u18 18) u82 82),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4280 u86 86),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1287,(R (R Z5296 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2223,(R (R Z6761 u18 18) u82 82),Z2223,Z2223⟩,⟨Z3124,Z7804,Z3124,Z3124⟩⟩,⟨⟨(R Z379 u24 24),(R Z4572 u36 36),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1492,Z5530,Z1492,Z1492⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7033,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3451⟩,⟨⟨(R u15 Z622 15),Z4823,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z5805,Z1817,Z1817⟩,⟨Z2690,(R (R Z7217 u18 18) u82 82),Z2690,Z2690⟩,Z3722⟩,⟨⟨Z926,Z5160,Z926,Z926⟩,⟨(R Z2001 u47 47),(R Z6268 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2953 113),Z7361,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1027,Z1027⟩,⟨Z2087,(R Z6544 u104 104),Z2087,Z2087⟩,⟨Z3018,Z7646,Z3018,Z3018⟩⟩,⟨⟨Z262,Z4358,Z262,Z262⟩,⟨(R Z1336 u82 82),(R Z5349 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,(R u126 Z3222 126)⟩,⟨⟨(R u65 Z452 65),(R Z4656 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u126 Z1545 126),Z5579,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2534 113),Z7113,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3531⟩,⟨⟨Z695,Z4892,Z695,Z695⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u118 Z2782 118),(R (R Z7240 u18 18) u82 82),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3795⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4190 u84 84) u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1153 u24 24),(R Z5230 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,(R Z6636 u104 104),Z2142,Z2142⟩,⟨Z3079,(R Z7715 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R Z297 u86 86),Z4414,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z5397 u86 86) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2340,Z6920,Z2340,Z2340⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z530 15),(R Z4761 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1733 u36 36),(R Z5753 u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u15 Z726 15),(R Z5076 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1926,Z6088,Z1926,Z1926⟩,⟨(R u127 Z2840 127),(R (R Z7261 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4244 u84 84),Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5275 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2158,Z6747,Z2158,Z2158⟩,⟨Z3105,Z7755,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z343 79),(R Z4488 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5474 u106 106),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2366,Z7000,Z2366,Z2366⟩,Z3372⟩,⟨⟨(R u76 Z601 76),(R Z4791 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1788 u36 36),(R Z5780 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,(R (R Z7184 u18 18) u82 82),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5113,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u118 Z1960 118),(R (R Z6188 u18 18) u82 82),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7284 u18 18) u82 82),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3938⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4292 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R Z5305 u84 84),Z1292,Z1292⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7822 u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4596 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1496 u95 95),(R Z5545 u36 36),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z7042 u18 18) u82 82),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3458⟩,⟨⟨(R u79 Z647 79),(R Z4863 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1852,(R Z5818 u106 106),Z1852,Z1852⟩,⟨(R Z2697 u84 84),(R (R Z7221 u18 18) u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3735⟩,⟨⟨Z961,Z5166,Z961,Z961⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z7387,Z2961,Z2961⟩,Z4020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27623 ok27623)
