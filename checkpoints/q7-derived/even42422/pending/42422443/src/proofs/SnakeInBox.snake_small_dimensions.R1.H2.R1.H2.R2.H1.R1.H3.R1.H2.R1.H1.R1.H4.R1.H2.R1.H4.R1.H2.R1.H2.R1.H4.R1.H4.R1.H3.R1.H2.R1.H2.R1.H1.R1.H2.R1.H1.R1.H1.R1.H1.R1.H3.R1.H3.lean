import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s18551 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 532521) (lf 8855365002464456196160) (lf 532521) (lf 532521)) (node (lf 9076798002144061472918) (lf 972886380290555912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111)) (node (node (lf 5301723143) (lf 138548129792016) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150619963546) (lf 93464864047116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 990873288056274964) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (node (lf 7047012361) (lf 12818645028) (lf 7047012361) (lf 7047012361)) (node (lf 7449731119) (lf 8117414162626811232298) (lf 7449731119) (lf 7449731119)) (lf 3391869)) (node (node (lf 1368227) (lf 1116998268757737518) (lf 1368227) (lf 1368227)) (node (lf 63228026216531) (lf 1004417079401119814) (lf 63228026216531) (lf 63228026216531)) (lf 66528306077753) (lf 864783498371137576))) (node (node (node (lf 7158066364012550996100) (lf 1080980471888609364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089973376620322978) (lf 963886874932985940) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 115454224138252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018097)) (node (node (lf 114359947894926) (lf 92362064068632) (lf 114359947894926) (lf 114359947894926)) (node (lf 1135012671898730652) (lf 14966128652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 936839987327189028) (lf 7315693605) (lf 7315693605)) (lf 3162451)) (node (node (lf 51129237020685) (lf 819747494782418984) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906513099) (lf 945860936248999974) (lf 15906513099) (lf 15906513099)) (node (lf 140753663541484) (lf 882806689014251576) (lf 140753663541484) (lf 140753663541484)) (lf 9664225296)) (node (node (lf 3825541159) (lf 1135043453861691438) (lf 3825541159) (lf 3825541159)) (node (lf 1744981) (lf 1062960569982378058) (lf 1744981) (lf 1744981)) (lf 8389615675) (lf 113262784528430))) (node (node (node (lf 4765048839) (lf 138551552344160) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 107764958093380) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 1098971775351734284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293461)) (node (node (lf 14161240211) (lf 14630469656) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595545760) (lf 118757188689940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 909830483788398628) (lf 16577781927) (lf 16577781927)) (lf 3293533)) (node (node (lf 221199) (lf 7600923341861002149928) (lf 221199) (lf 221199)) (node (lf 61028331806795) (lf 1004418177570586674) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 8117513256112264724548) (lf 2007157) (lf 2007157)) (lf 107214597963800)) (node (node (lf 102266058326154) (lf 136351925076026) (lf 102266058326154) (lf 102266058326154)) (node (lf 134705007206611) (lf 129757339123820) (lf 134705007206611) (lf 134705007206611)) (lf 68727329366077) (lf 13825761358))) (node (node (node (lf 92368641532038) (lf 819734300642885648) (lf 92368641532038) (lf 92368641532038)) (node (lf 136352328261814) (lf 1004413776705437704) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 107759119400972) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 954848892909928580) (lf 756690502392545308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5839118407) (lf 107758515421220) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 108858631045156) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 1564815) (lf 786478) (lf 1564815) (lf 1564815)) (node (lf 7583965263) (lf 891820484734795844) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004498644) (lf 1098997069891141706) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 10469269532)) (node (node (lf 892941) (lf 14362083414) (lf 892941) (lf 892941)) (node (lf 9003002017000365523092) (lf 74773770305544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1056887) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 954876383787122766) (lf 1106053) (lf 1106053)) (node (lf 925761) (lf 1080969471202164800) (lf 925761) (lf 925761)) (node (lf 136354006221012) (lf 118756383457288) (lf 136354006221012) (lf 136354006221012)) (lf 8658067577)) (node (node (lf 13892722831) (lf 837748701971038224) (lf 13892722831) (lf 13892722831)) (node (lf 4094124061) (lf 122608700391436) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 972885281584218132) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 6107389979) (lf 8043708243428550230044) (lf 6107389979) (lf 6107389979)) (node (lf 7047094281) (lf 129749620613156) (lf 7047094281) (lf 7047094281)) (node (lf 16040943823) (lf 882798992432857130) (lf 16040943823) (lf 16040943823)) (lf 3539325)) (node (node (lf 1368103) (lf 1080977167783411758) (lf 1368103) (lf 1368103)) (node (lf 102158438020455122562727954) (lf 990900776048754758) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 13872528070710125199416) (lf 963877533915988008))) (node (node (node (lf 2483101701) (lf 117660831187030) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 1080980466318442580) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 129749620129804) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 3422724115) (lf 981877083783626776) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 134155384815628) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 828755793682972708) (lf 16443613413) (lf 16443613413)) (lf 3293523)) (node (node (lf 85837127663781805736280084) (lf 1080956277062221864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14832771269) (lf 105014501376038) (lf 14832771269) (lf 14832771269)) (node (lf 140753663525072) (lf 9002902924058358759484) (lf 140753663525072) (lf 140753663525072)) (lf 927848735286345744)) (node (node (lf 57727112241161) (lf 116560447045686) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 122610043715664) (lf 64327135158341) (lf 64327135158341)) (lf 16980599003) (lf 10939531310))) (node (node (node (lf 13355835527) (lf 9663873040) (lf 13355835527) (lf 13355835527)) (node (lf 31339772715033) (lf 666607518017028104) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 891816085010481164) (lf 121510733455517) (lf 121510733455517)) (lf 3490073)) (node (node (lf 15944596496403) (lf 16912449560) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 1062930883168428052) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 990895278289027108) (lf 8121032805) (lf 8121032805)) (lf 3440993)) (node (node (lf 86441664369572614215221262) (lf 9150449844055423057960) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929432590) (lf 1099000916571226162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724918087124272316500) (lf 9003002007648207601732) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 117658683621400)) (node (node (lf 352293) (lf 131954281152576) (lf 352293) (lf 352293)) (node (lf 121510599237829) (lf 74769206706184) (lf 121510599237829) (lf 121510599237829)) (lf 114852675792889672658288700) (lf 14228676692))) (node (node (node (lf 5033271307) (lf 1080943082922688528) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 118756383383560) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 108858631045132) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162419)) (node (node (lf 5838675991) (lf 864776894657445916) (lf 5838675991) (lf 5838675991)) (node (lf 127008023109831) (lf 122608834625572) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1062963868517138468) (lf 8389501029) (lf 8389501029)) (lf 3178869)) (node (node (lf 6509830173) (lf 837769590141796398) (lf 6509830173) (lf 6509830173)) (node (lf 7584096337) (lf 1004417079266902084) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 990906274210873424) (lf 8121147479) (lf 8121147479)) (lf 878301993364799516)) (node (node (lf 7315365901) (lf 16107044960) (lf 7315365901) (lf 7315365901)) (node (lf 12618104422856248573974) (lf 7305658325498614562824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 974943) (lf 981891933365026870)))) (node (node (node (node (lf 1597573) (lf 1080977173353726030) (lf 1597573) (lf 1597573)) (node (lf 11216124835161132302352) (lf 8855392031758801862734) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 51133398278219) (lf 91262015537164) (lf 51133398278219) (lf 51133398278219)) (lf 8658034801)) (node (node (lf 1187857) (lf 927820694518611984) (lf 1187857) (lf 1187857)) (node (lf 8389140541) (lf 122609505796108) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 9002902902068126203924) (lf 1990851) (lf 1990851)) (lf 3260747)) (node (node (lf 14698127515) (lf 9298113862040845713436) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519691862294538) (lf 860285396503117862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 972891880130478122) (lf 62129722695761) (lf 62129722695761)) (lf 3441023)) (node (node (lf 127005875314855) (lf 117654187327534) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211795902611) (lf 1099000917913403462) (lf 118211795902611) (lf 118211795902611)) (lf 136905641107641) (lf 1135014319756378152))) (node (node (node (lf 2483200005) (lf 119859854442586) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957927) (lf 981902372954128470) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 828755793682972684) (lf 68725718605909) (lf 68725718605909)) (lf 3318163)) (node (node (lf 5570256915) (lf 376856) (lf 5570256915) (lf 5570256915)) (node (lf 1564859) (lf 882786897200971796) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 936842186350477348) (lf 7449944167) (lf 7449944167)) (lf 3424599)) (node (node (lf 103914386186389) (lf 117659019165736) (lf 103914386186389) (lf 103914386186389)) (node (lf 1062970472298791108) (lf 1004410480452206634) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7718199347) (lf 8117459212916736180292) (lf 7718199347) (lf 7718199347)) (lf 89619862126608)) (node (node (lf 57727112224777) (lf 131953610063926) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995510293) (lf 115455701016658) (lf 51132995510293) (lf 51132995510293)) (lf 16846250203) (lf 138549404860462))) (node (node (node (lf 1122313) (lf 702640709794234384) (lf 1122313) (lf 1122313)) (node (lf 66524816023593) (lf 860278797419986952) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 118759872757772) (lf 14832803997) (lf 14832803997)) (lf 3359007)) (node (node (lf 10182981046450943836164) (lf 1116998268757737496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 122606686879780) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 936856480001851428) (lf 8255266891) (lf 8255266891)) (lf 3539297)) (node (node (lf 1564833) (lf 9298113868637915480104) (lf 1564833) (lf 1564833)) (node (lf 131405532684431) (lf 1004417078461595704) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 936857581124190278) (lf 136905641320661) (lf 136905641320661)) (lf 131954482479128)) (node (node (lf 2885984269) (lf 119860592590926) (lf 2885984269) (lf 2885984269)) (node (lf 119311307415701) (lf 891787497707765768) (lf 119311307415701) (lf 119311307415701)) (lf 139105067180221) (lf 1335392))) (node (node (node (lf 13624500363) (lf 105562780467216) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 1062924286098661384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450596896) (lf 1098993765584617484) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522871)) (node (node (lf 12282159239) (lf 1134992876326207516) (lf 12282159239) (lf 12282159239)) (node (lf 1035941177349128326) (lf 114362027737124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 14496366628) (lf 16175177957) (lf 16175177957)) (lf 3375481)) (node (node (lf 6509830161) (lf 1116992771199516718) (lf 6509830161) (lf 6509830161)) (node (lf 12396716473473078771728) (lf 122610043617348) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 134154915053672) (lf 16712130791) (lf 16712130791)) (lf 89620667432988)) (node (node (lf 532527) (lf 138554572243056) (lf 532527) (lf 532527)) (node (lf 135804250415303) (lf 7305676339897124077576) (lf 135804250415303) (lf 135804250415303)) (lf 2105583) (lf 1135014320695902262)))) (node (node (node (node (lf 1597575) (lf 981901280086278228) (lf 1597575) (lf 1597575)) (node (lf 102816619585683) (lf 1080977167783559246) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 107756703219724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657838145)) (node (node (lf 114909770817673) (lf 981863890047156240) (lf 114909770817673) (lf 114909770817673)) (node (lf 139101174472891) (lf 14967046156) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 9002956945263654748180) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 14698111115) (lf 9298140883638609985564) (lf 14698111115) (lf 14698111115)) (node (lf 14698504331) (lf 882810541465698342) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 1062942977796407338) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 878294295977984016)) (node (node (lf 1035927981061849222) (lf 136347495694382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056162730178) (lf 122610043666506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1153058410315055288) (lf 107214866432046))) (node (node (node (lf 13221568645) (lf 131952334995552) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925158) (lf 1117012562409160794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 936842186350477324) (lf 53332555767837) (lf 53332555767837)) (lf 3326221)) (node (node (lf 12013707411) (lf 12214255640) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171361) (lf 1004413777510744084) (lf 106115557171361) (lf 106115557171361)) (node (lf 6912794663) (lf 1098971775351734308) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 270363) (lf 138549740404776) (lf 270363) (lf 270363)) (node (lf 129757137682628) (lf 882803389875388466) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662515) (lf 9002920942854914785348) (lf 16443662515) (lf 16443662515)) (lf 10939121688)) (node (node (lf 11342758024) (lf 113262180548666) (lf 11342758024) (lf 11342758024)) (node (lf 119311307530437) (lf 122610312216668) (lf 119311307530437) (lf 119311307530437)) (lf 2072701) (lf 12483584058))) (node (node (node (lf 92918464454791) (lf 92368640737296) (lf 92918464454791) (lf 92918464454791)) (node (lf 136902151184567) (lf 1004410478170505224) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1098981670956531724) (lf 1826911) (lf 1826911)) (lf 3260709)) (node (node (lf 85771907383428) (lf 119853210615832) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369674949) (lf 122607894986788) (lf 15369674949) (lf 15369674949)) (node (lf 16846266603) (lf 107759119400996) (lf 16846266603) (lf 16846266603)) (lf 3342691)) (node (node (lf 1826971) (lf 12885426222) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125265038) (lf 1062972119954849848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205973) (lf 1098997069622706246) (lf 136905641205973) (lf 136905641205973)) (lf 756694358065217564)) (node (node (lf 303117) (lf 138552290541646) (lf 303117) (lf 303117)) (node (lf 9003002018649834406084) (lf 765686706262540296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104127525053) (lf 16107462768))) (node (node (node (lf 1171471) (lf 119856431841296) (lf 1171471) (lf 1171471)) (node (lf 138001394393259) (lf 14965571596) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 846758097832935444) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 31337759285257) (lf 116558702215196) (lf 31337759285257) (lf 31337759285257)) (node (lf 7047012421) (lf 14496292900) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 936839988938145830) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 12953329809) (lf 954868679756480558) (lf 12953329809) (lf 12953329809)) (node (lf 16174948497) (lf 1062957271447494724) (lf 16174948497) (lf 16174948497)) (lf 16577781975) (lf 107213658374184)) (node (node (lf 7583686697) (lf 954865382027067450) (lf 7583686697) (lf 7583686697)) (node (lf 118211661586583) (lf 7674728314962298044424) (lf 118211661586583) (lf 118211661586583)) (lf 2056431) (lf 981891933633462330))))) (node (node (node (node (node (lf 155655) (lf 981890282822516800) (lf 155655) (lf 155655)) (node (lf 335889) (lf 9298086860234290741312) (lf 335889) (lf 335889)) (node (lf 9076798001593970114710) (lf 891787499989942280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079)) (node (node (lf 5301985295) (lf 7084369458605781860368) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 122607894986764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 9002857866071852417044) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 1946378259) (lf 138548935098396) (lf 1946378259) (lf 1946378259)) (node (lf 7047094341) (lf 6980100132) (lf 7047094341) (lf 7047094341)) (node (lf 16175194347) (lf 8707709972986590625834) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 1400995) (lf 1135012667535654958) (lf 1400995) (lf 1400995)) (node (lf 50033618214931) (lf 945864779774967878) (lf 50033618214931) (lf 50033618214931)) (lf 13872528070710259515448) (lf 878307491728326696))) (node (node (node (lf 1089541) (lf 1135023667417153620) (lf 1089541) (lf 1089541)) (node (lf 1089971177395601554) (lf 981901273442500692) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 14495809548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018049)) (node (node (lf 936836693155233928) (lf 11274616856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138551150198940) (lf 129749620613132) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 118758396182564) (lf 7852564549) (lf 7852564549)) (lf 3195219)) (node (node (lf 51131384569877) (lf 864783491727212584) (lf 51131384569877) (lf 51131384569877)) (node (lf 14832722117) (lf 1004418176765280294) (lf 14832722117) (lf 14832722117)) (node (lf 132507124990160) (lf 7674737348549831868472) (lf 132507124990160) (lf 132507124990160)) (lf 13087408144)) (node (node (lf 2751782921) (lf 102266795671606) (lf 2751782921) (lf 2751782921)) (node (lf 51132995625029) (lf 1062972121162809418) (lf 51132995625029) (lf 51132995625029)) (lf 8255332411) (lf 116561319460910))) (node (node (node (lf 11208302727) (lf 1117024662070427760) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558569) (lf 14967046207) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492372788973043740) (lf 1062947375842476044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326229)) (node (node (lf 14161436819) (lf 786456) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151776) (lf 122610043224084) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 936852081955274788) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 778267) (lf 7822284270745919422504) (lf 778267) (lf 778267)) (node (lf 61028331806791) (lf 118759201955890) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867109) (lf 9002956971651933814852) (lf 68727597867109) (lf 68727597867109)) (lf 107214866432024)) (node (node (lf 128655344099490) (lf 116561118134336) (lf 128655344099490) (lf 128655344099490)) (node (lf 134704470319301) (lf 134155385634932) (lf 134704470319301) (lf 134704470319301)) (lf 68727329235005) (lf 13826023502))) (node (node (node (lf 92368641532036) (lf 864770297587679248) (lf 92368641532036) (lf 92368641532036)) (node (lf 136351858475176) (lf 1004417075240370184) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 1062957271447273484) (lf 1827035) (lf 1827035)) (lf 3408175)) (node (node (lf 116558702747780) (lf 92369446043676) (lf 116558702747780) (lf 116558702747780)) (node (lf 5839052807) (lf 122608700391460) (lf 5839052807) (lf 5839052807)) (node (lf 15772246187) (lf 1062958370958917668) (lf 15772246187) (lf 15772246187)) (lf 3441009)) (node (node (lf 1826959) (lf 16107044910) (lf 1826959) (lf 1826959)) (node (lf 5436465169) (lf 1004411581708681284) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980628) (lf 9003002010946742485066) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 10940022812)) (node (node (lf 4093943821) (lf 14630518874) (lf 4093943821) (lf 4093943821)) (node (lf 9003002018649834291348) (lf 1062924286098178056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1056863) (lf 878307492667850806)))) (node (node (node (node (lf 1138821) (lf 963883583041880142) (lf 1138821) (lf 1138821)) (node (lf 925713) (lf 1135012667535917120) (lf 925713) (lf 925713)) (node (lf 136354006221012) (lf 81366276538380) (lf 136354006221012) (lf 136354006221012)) (lf 8658067569)) (node (node (lf 13892706443) (lf 864770299735310352) (lf 13892706443) (lf 13892706443)) (node (lf 8389107771) (lf 108858027065356) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 8117450179329202356244) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 10537361555) (lf 8043735265026314502172) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 129757338239012) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 7674737340853250474026) (lf 16040911055) (lf 16040911055)) (lf 3359103)) (node (node (lf 56628540203047) (lf 1117005965339246638) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 108858631249990) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 136905775554777) (lf 981891932425502760))) (node (node (node (lf 1409392645) (lf 1080981571400237142) (lf 1409392645) (lf 1409392645)) (node (lf 31339772796967) (lf 1117009263874277460) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 134148203511820) (lf 53332555817045) (lf 53332555817045)) (lf 3219847)) (node (node (lf 5570207763) (lf 1080956277062172696) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 81370236092436) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 846770192460890148) (lf 15906676933) (lf 15906676933)) (lf 3342675)) (node (node (lf 85837127663781805736280076) (lf 100066832859176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906513093) (lf 1062954526560845862) (lf 15906513093) (lf 15906513093)) (node (lf 1990771) (lf 7674737355146901635140) (lf 1990771) (lf 1990771)) (lf 954870333050617872)) (node (node (lf 2751766537) (lf 117659958689846) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 118761349439570) (lf 46734814781461) (lf 46734814781461)) (lf 16980598971) (lf 13087014958))) (node (node (node (lf 11208417415) (lf 864770297587499024) (lf 11208417415) (lf 11208417415)) (node (lf 66524279136297) (lf 1004384089891045384) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 909830483788398604) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 46731190542357) (lf 864791188308672536) (lf 46731190542357) (lf 46731190542357)) (node (lf 614467) (lf 1062972117538930708) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 103361072824356) (lf 8121098345) (lf 8121098345)) (lf 3473761)) (node (node (lf 1319067) (lf 927833888658145320) (lf 1319067) (lf 1319067)) (node (lf 131405666967751) (lf 882806688410271800) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936101522781798484) (lf 7748542346939895201862) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 117660831105048)) (node (node (lf 499755) (lf 136352327729216) (lf 499755) (lf 499755)) (node (lf 134705007239381) (lf 765686706262343688) (lf 134705007239381) (lf 134705007239381)) (lf 114852675792889672121417788) (lf 14362894422))) (node (node (node (lf 5033517067) (lf 1116971880478523408) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 122610043125768) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 1062958370958917644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326259)) (node (node (lf 5838659603) (lf 927827290380156956) (lf 5838659603) (lf 5838659603)) (node (lf 118211393151111) (lf 111063492804644) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 118761349333028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277173)) (node (node (lf 2214797329) (lf 864791188308672558) (lf 2214797329) (lf 2214797329)) (node (lf 6510223377) (lf 945863680263340100) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 118761349513298) (lf 8121147447) (lf 8121147447)) (lf 927848736091652124)) (node (node (lf 3154468903) (lf 16643981408) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 747672311913824264) (lf 119311441748167) (lf 119311441748167)) (lf 115457138689183988937637950) (lf 107214598307894)))) (node (node (node (node (lf 1138823) (lf 1135020368882270286) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 963883576398102606) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 93461307228172) (lf 67626206978131) (lf 67626206978131)) (lf 8658034785)) (node (node (lf 5435957261) (lf 8855364976076177129488) (lf 5435957261) (lf 5435957261)) (node (lf 68723839311901) (lf 115455096930316) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 9002920916466635718676) (lf 1990819) (lf 1990819)) (lf 3293515)) (node (node (lf 12550627475) (lf 8043744272225569259548) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385788735498) (lf 1004400584578973734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 936842187961401386) (lf 7584194665) (lf 7584194665)) (lf 3506559)) (node (node (lf 819747502366670982) (lf 1080981565829988398) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 133605361361107) (lf 945866978798223434) (lf 133605361361107) (lf 133605361361107)) (lf 141303956054201) (lf 1335342))) (node (node (node (lf 4630683653) (lf 1080983770423492698) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 1135024762163822678) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 846770192460890124) (lf 51133398294557) (lf 51133398294557)) (lf 3326211)) (node (node (lf 5570453523) (lf 105557411610648) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 1004410478975811604) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 118758664650788) (lf 7986815079) (lf 7986815079)) (lf 3490135)) (node (node (lf 121508719730837) (lf 11275075624) (lf 121508719730837) (lf 121508719730837)) (node (lf 120960239354052) (lf 122610043404330) (lf 120960239354052) (lf 120960239354052)) (node (lf 16577896691) (lf 891820485338775620) (lf 16577896691) (lf 16577896691)) (lf 1135014318145765392)) (node (node (lf 7046766601) (lf 136351656640566) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045589) (lf 1062964968028889170) (lf 64327672045589) (lf 64327672045589)) (lf 16846250171) (lf 138551552344110))) (node (node (node (lf 1677860873) (lf 85771570872336) (lf 1677860873) (lf 1677860873)) (node (lf 66524816023577) (lf 1004393985495842824) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 990895278289027084) (lf 139103053717661) (lf 139103053717661)) (lf 3490079)) (node (node (lf 10182981046451145187332) (lf 113256140750872) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1663171) (lf 105014769303588) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 945863679390810148) (lf 7181262891) (lf 7181262891)) (lf 3162467)) (node (node (lf 1826977) (lf 1080956277062631464) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297862) (lf 118760075100216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 972892981521170502) (lf 139104664576213) (lf 139104664576213)) (lf 136350381572120)) (node (node (lf 7315218469) (lf 13825212494) (lf 7315218469) (lf 7315218469)) (node (lf 134704738771093) (lf 74773770108936) (lf 134704738771093) (lf 134704738771093)) (lf 141304224719069) (lf 786499))) (node (node (node (lf 909820593553129611) (lf 113259361976336) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399648939) (lf 1099000913752653832) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 14496366604) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (node (lf 1035945575395639430) (lf 122609505796132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 129756868476964) (lf 16980517101) (lf 16980517101)) (lf 3408249)) (node (node (lf 6510092321) (lf 1135007169977434158) (lf 6510092321) (lf 6510092321)) (node (lf 16174948559) (lf 990899676537126980) (lf 16174948559) (lf 16174948559)) (lf 16712130775) (lf 107212853477404)) (node (node (lf 385041) (lf 138555109113976) (lf 385041) (lf 385041)) (node (lf 119311441649815) (lf 765686710423339016) (lf 119311441649815) (lf 119311441649815)) (lf 2105567) (lf 864793393975787578)))) (node (node (node (node (lf 1204363) (lf 116554675683363) (lf 1204363) (lf 1204363)) (node (lf 133603213631667) (lf 1135020364117311566) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 108856349065228) (lf 138003542139091) (lf 138003542139091)) (lf 17249050873)) (node (node (lf 87970662170760) (lf 1080943082923098128) (lf 87970662170760) (lf 87970662170760)) (node (lf 139100906021021) (lf 120952655151116) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1098997066267262996) (lf 7852597349) (lf 7852597349)) (lf 3457359)) (node (node (lf 14698373275) (lf 1080949679992864796) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 1004410480183771174) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107217) (lf 9003001997752602951730) (lf 132507192107217) (lf 132507192107217)) (lf 107212047761424)) (node (node (lf 1384489) (lf 138546787385390) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 990902975072010314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615731) (lf 105564055535662))) (node (node (node (lf 13221666949) (lf 131954482479200) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925142) (lf 1135039055815114848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 118758664650764) (lf 68725987057693) (lf 68725987057693)) (lf 3457297)) (node (node (lf 14161191059) (lf 12885426200) (lf 14161191059) (lf 14161191059)) (node (lf 141300197728441) (lf 1004417076045676564) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1062950674377408548) (lf 16040911047) (lf 16040911047)) (lf 3195229)) (node (node (lf 270359) (lf 7084369471799921393704) (lf 270359) (lf 270359)) (node (lf 129757137731780) (lf 1004410480989077554) (lf 129757137731780) (lf 129757137731780)) (node (lf 16846315699) (lf 936856481612562500) (lf 16846315699) (lf 16846315699)) (lf 13086605336)) (node (node (lf 101166412513416) (lf 116560715481146) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704738771155) (lf 14496366687) (lf 134704738771155) (lf 134704738771155)) (lf 68727732084829) (lf 13087752250))) (node (node (node (lf 92918464454789) (lf 7084306408210998558736) (lf 92918464454789) (lf 92918464454789)) (node (lf 136901614297257) (lf 891787499385962504) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 891820483057057804) (lf 794719) (lf 794719)) (lf 3309861)) (node (node (lf 954848892909928580) (lf 1117012562409111576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369543813) (lf 103360468844580) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 1062957271447273508) (lf 15906726091) (lf 15906726091)) (lf 3506539)) (node (node (lf 1237135) (lf 13825065006) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 1099000916973879352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298276040563618513108) (lf 936859780147445834) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878294296783290396)) (node (node (lf 892965) (lf 14227865684) (lf 892965) (lf 892965)) (node (lf 8117540287063797563540) (lf 846751500763168776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445872513900345131228) (lf 16107044931))) (node (node (node (lf 3154255887) (lf 9664462864) (lf 3154255887) (lf 3154255887)) (node (lf 138001260044443) (lf 105014500835340) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 882786895388770324) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 10330320810210796666888) (lf 119857237147676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4765294601) (lf 14967046180) (lf 4765294601) (lf 4765294601)) (node (lf 7584211023) (lf 118758396723238) (lf 7584211023) (lf 7584211023)) (lf 3187075)) (node (node (lf 303139) (lf 981890277923356718) (lf 303139) (lf 303139)) (node (lf 131955422773392) (lf 1062972120760156228) (lf 131955422773392) (lf 131955422773392)) (lf 16577781943) (lf 11275624488)) (node (node (lf 4362461201) (lf 963872581281824826) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571270) (lf 972885280778911752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056415) (lf 102265520914490))))) (node (node (node (node (node (lf 286739) (lf 981891934036115520) (lf 286739) (lf 286739)) (node (lf 925737) (lf 9298122889031309770816) (lf 925737) (lf 925737)) (node (lf 136903762043093) (lf 972891877848776712) (lf 136903762043093) (lf 136903762043093)) (lf 9445859000902036996286)) (node (node (lf 9731956875) (lf 819734303461523472) (lf 9731956875) (lf 9731956875)) (node (lf 1548349) (lf 105015977410572) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 7305793440084505690132) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 3959660571) (lf 8043600157037493141532) (lf 3959660571) (lf 3959660571)) (node (lf 5436383241) (lf 14966128676) (lf 5436383241) (lf 5436383241)) (node (lf 16175194343) (lf 7305793452179133595690) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 1466531) (lf 954876376337989678) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 1004418178912763974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 13872496543863466164280) (lf 927848736896958504))) (node (node (node (lf 872488965) (lf 981902379597906006) (lf 872488965) (lf 872488965)) (node (lf 1089973376418857106) (lf 9150566961834990714964) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 120952453365772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952513)) (node (node (lf 114359947894920) (lf 819747494782369816) (lf 114359947894920) (lf 114359947894920)) (node (lf 138551351550108) (lf 129757338238988) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852564517) (lf 91266444738596) (lf 7852564517) (lf 7852564517)) (lf 3227987)) (node (node (lf 51131384569869) (lf 954855485616799784) (lf 51131384569869) (lf 51131384569869)) (node (lf 15906463941) (lf 118760074952742) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731837136) (lf 891813888269008952) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 878301992559493136)) (node (node (lf 7046766631) (lf 105565330604086) (lf 7046766631) (lf 7046766631)) (node (lf 64327672045651) (lf 1098989367538040895) (lf 64327672045651) (lf 64327672045651)) (lf 8255266875) (lf 117660831105070))) (node (node (node (lf 13355786375) (lf 1135039060579942512) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 74773166129160) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 1062950674377408524) (lf 14832853205) (lf 14832853205)) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 16107044888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119008) (lf 990873288258060308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032807) (lf 945859281344233508) (lf 8121032807) (lf 8121032807)) (lf 3375457)) (node (node (lf 188431) (lf 864783493874843688) (lf 188431) (lf 188431)) (node (lf 61028197556295) (lf 122610043469874) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 118760409989188) (lf 68727597867093) (lf 68727597867093)) (lf 107215269134360)) (node (node (lf 128654337392778) (lf 119859653066816) (lf 128654337392778) (lf 128654337392778)) (node (lf 117112149942421) (lf 1062970465587028060) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658419804) (lf 14227767331))) (node (node (node (lf 1138699) (lf 954842291477266448) (lf 1138699) (lf 1138699)) (node (lf 1116998273120780456) (lf 945830694914506760) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 1098986069003108364) (lf 1827031) (lf 1827031)) (lf 3506479)) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 1237015) (lf 1237015)) (node (lf 47834057990151) (lf 108864469516324) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941613) (lf 118761215098916) (lf 1941613) (lf 1941613)) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 16643981358) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 909834883244310596) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135043461982748884) (lf 945870277937086544) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 10469531676)) (node (node (lf 7315365925) (lf 131956025983066) (lf 7315365925) (lf 7315365925)) (node (lf 1761367) (lf 6272640657369000624136) (lf 1761367) (lf 1761367)) (lf 1007735) (lf 927848737836482614)))) (node (node (node (node (lf 1204357) (lf 981897981551394894) (lf 1204357) (lf 1204357)) (node (lf 4362412049) (lf 8043735292514105196622) (lf 4362412049) (lf 4362412049)) (node (lf 16644776150) (lf 846758097832804364) (lf 16644776150) (lf 16644776150)) (lf 8658067553)) (node (node (lf 13892706439) (lf 8855301925681393827856) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 122608834625548) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 9002893894868871446548) (lf 1925315) (lf 1925315)) (lf 3162443)) (node (node (lf 10537361547) (lf 954848889352650780) (lf 10537361547) (lf 10537361547)) (node (lf 12175328519692063694914) (lf 134148203995172) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080995317913796814) (lf 891806191687614506) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 1135020364117164078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953392339) (lf 1062972120894373958) (lf 120410953392339) (lf 120410953392339)) (lf 136905775325369) (lf 107213658783784))) (node (node (node (lf 2483134469) (lf 1135024766928781398) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 1135023662652194900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 91266444738572) (lf 68725987057755) (lf 68725987057755)) (lf 3260675)) (node (node (lf 5570224147) (lf 1116985074618007576) (lf 5570224147) (lf 5570224147)) (node (lf 516143) (lf 122605478903828) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 882798990016725028) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 105564391079976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906611409) (lf 1098983323579875366) (lf 15906611409) (lf 15906611409)) (node (lf 7852679251) (lf 7748524331441874059332) (lf 7852679251) (lf 7852679251)) (lf 963877532305375248)) (node (node (lf 7046766629) (lf 119858981978166) (lf 7046766629) (lf 7046766629)) (node (lf 64327135158293) (lf 122610043732050) (lf 64327135158293) (lf 64327135158293)) (lf 16846315739) (lf 131952334995502))) (node (node (node (lf 13355901063) (lf 79171279847440) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136281) (lf 74773166325768) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 936852081955274764) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 10182981046451145187346) (lf 1116992771199516696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 680003) (lf 1099000914557960212) (lf 680003) (lf 680003)) (node (lf 8121032745) (lf 1062952873400696868) (lf 8121032745) (lf 8121032745)) (lf 3490145)) (node (node (lf 1319063) (lf 8855364989270316662824) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 1004410481391730744) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566740) (lf 9002920943954426413126) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 119859854393368)) (node (node (lf 352269) (lf 138551351017536) (lf 352269) (lf 352269)) (node (lf 121510599237781) (lf 846751500762972168) (lf 121510599237781) (lf 121510599237781)) (lf 114852675792886373586534460) (lf 14631329882))) (node (node (node (lf 11476787339) (lf 100065222246416) (lf 11476787339) (lf 11476787339)) (node (lf 94902964506261946789871642) (lf 990866691188293640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 118761215098892) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359031)) (node (node (lf 5838921751) (lf 85768349794332) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575865442498) (lf 111057050353700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 990907372917112868) (lf 16175177963) (lf 16175177963)) (lf 3309941)) (node (node (lf 4362346521) (lf 100062001020974) (lf 4362346521) (lf 4362346521)) (node (lf 7583965201) (lf 1004418178778546244) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 1098997070428012626) (lf 7986667575) (lf 7986667575)) (lf 963877533110681628)) (node (node (lf 91277957943849737030778894) (lf 16912449632) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415315) (lf 6567806576947399835656) (lf 135804250415315) (lf 135804250415315)) (lf 2105595) (lf 1080971125167358006)))) (node (node (node (node (lf 1204359) (lf 963886881576763476) (lf 1204359) (lf 1204359)) (node (lf 11289920813158002606098) (lf 981897974907617358) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 101158828146700) (lf 67626072694859) (lf 67626072694859)) (lf 8658034753)) (node (node (lf 82209907356971112272592904) (lf 8043735258429244735504) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107741) (lf 122609640030220) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 972892978165727252) (lf 1597603) (lf 1597603)) (lf 3342667)) (node (node (lf 14698111123) (lf 8855419025868775440412) (lf 14698111123) (lf 14698111123)) (node (lf 14698537163) (lf 860288695038050342) (lf 14698537163) (lf 14698537163)) (node (lf 7584194641) (lf 1098997067743658026) (lf 7584194641) (lf 7584194641)) (lf 107212047581200)) (node (node (lf 1035920284480454790) (lf 1080983764853276718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 133605361377491) (lf 1004418179181199434) (lf 133605361377491) (lf 133605361377491)) (lf 1153058410315284696) (lf 1597486))) (node (node (node (lf 4630814725) (lf 1117012562409111587) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 9298239994716249522262) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 882798990016725004) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 10134659219) (lf 131948911902744) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 1004411578487455764) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 93465468026916) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 990879889489084564) (lf 131952670539816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129756332376260) (lf 93465468461098) (lf 129756332376260) (lf 129756332376260)) (node (lf 16846332147) (lf 9002902928456405270596) (lf 16846332147) (lf 16846332147)) (lf 107212852920344)) (node (node (lf 101716168335497) (lf 138550679928886) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135043605) (lf 1062972121699680338) (lf 64327135043605) (lf 64327135043605)) (lf 16846119099) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 702640713149677584) (lf 2751602697) (lf 2751602697)) (node (lf 66524279021593) (lf 1004403881100640264) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 103361072824332) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 117108525670547) (lf 1117005965339246616) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 122606955348004) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261412394) (lf 118760409694244) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3260771)) (node (node (lf 1269911) (lf 12214255662) (lf 1269911) (lf 1269911)) (node (lf 8191291231262545068174) (lf 122610043519032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 9002956972751445442630) (lf 139104933028069) (lf 139104933028069)) (lf 136352529055768)) (node (node (lf 7315218445) (lf 131955220676686) (lf 7315218445) (lf 7315218445)) (node (lf 134705007206597) (lf 1062924286097981448) (lf 134705007206597) (lf 134705007206597)) (lf 141304224653501) (lf 1597536))) (node (node (node (lf 1946296333) (lf 116557896908816) (lf 1946296333) (lf 1946296333)) (node (lf 103916399648923) (lf 122605478772748) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 129756868476940) (lf 942187) (lf 942187)) (lf 3391803)) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 115455096930340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 134154915053604) (lf 16980484325) (lf 16980484325)) (lf 3424633)) (node (node (lf 10805813393) (lf 864793387331960878) (lf 10805813393) (lf 10805813393)) (node (lf 14027448465) (lf 1004423676336767044) (lf 14027448465) (lf 14027448465)) (lf 16712130743) (lf 1080971123422527516)) (node (node (lf 925743) (lf 9150449851752004452406) (lf 925743) (lf 925743)) (node (lf 135804250415255) (lf 8707628889501600137224) (lf 135804250415255) (lf 135804250415255)) (lf 2105535) (lf 927848738104918074)))) (node (node (node (node (lf 1597579) (lf 116559172075604) (lf 1597579) (lf 1597579)) (node (lf 133603213598867) (lf 9298239990318203011150) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 111055640756236) (lf 121510733439131) (lf 121510733439131)) (lf 17249050865)) (node (node (lf 936836693155233928) (lf 1134986279256850448) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 139101174472861) (lf 122610311200780) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 9003001981259928535060) (lf 7047258181) (lf 7047258181)) (lf 3490127)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 1004413778718703654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419347153) (lf 7305793459875714990136) (lf 141303419347153) (lf 141303419347153)) (lf 9663963152)) (node (node (lf 2751782949) (lf 1117024657037197358) (lf 2751782949) (lf 2751782949)) (node (lf 8929206032956583854226) (lf 1004423676739420234) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8389615723) (lf 107215269134382))) (node (node (node (lf 1105927) (lf 136352529055840) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 14965792804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 93465468026892) (lf 68725718556701) (lf 68725718556701)) (lf 3178773)) (node (node (lf 12013723795) (lf 13825064984) (lf 12013723795) (lf 12013723795)) (node (lf 869299194305118368) (lf 945837291984273428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 882808885621522468) (lf 16040911015) (lf 16040911015)) (lf 3244381)) (node (node (lf 778273) (lf 8855256902879259574312) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 1004411580500721714) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 9002947964452679057476) (lf 16309182643) (lf 16309182643)) (lf 1335320)) (node (node (lf 12349415560) (lf 12483035194) (lf 12349415560) (lf 12349415560)) (node (lf 119311307530389) (lf 14967046248) (lf 119311307530389) (lf 119311307530389)) (lf 70926889558109) (lf 13087801408))) (node (node (node (lf 79174032212100) (lf 8855193839290336739344) (lf 79174032212100) (lf 79174032212100)) (node (lf 136902151184553) (lf 1004411577682149384) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 118760409694220) (lf 778331) (lf 778331)) (lf 3326245)) (node (node (lf 116558702747794) (lf 131948912312344) (lf 116558702747794) (lf 116558702747794)) (node (lf 1026937276495052932) (lf 122608163455012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 936857579513495588) (lf 15906726059) (lf 15906726059)) (lf 3178861)) (node (node (lf 1564823) (lf 14227767342) (lf 1564823) (lf 1564823)) (node (lf 1712209) (lf 1004410481660166204) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863588) (lf 8117513259410799607882) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620667023388)) (node (node (lf 499725) (lf 131955623329876) (lf 499725) (lf 499725)) (node (lf 9003002018649834406036) (lf 882780298319003656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445872513900345000124) (lf 16107724912))) (node (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029098) (lf 122606686879756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 945837291111481364) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 10330428900450345598996) (lf 10469769244) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7047094343) (lf 120952655151140) (lf 7047094343) (lf 7047094343)) (node (lf 7584210991) (lf 1062940778773151782) (lf 7584210991) (lf 7584210991)) (lf 3219847)) (node (node (lf 319523) (lf 105559559241774) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 1099000917779185732) (lf 1728595) (lf 1728595)) (lf 16577650871) (lf 13087604776)) (node (node (lf 7583834159) (lf 1080966172667281466) (lf 7583834159) (lf 7583834159)) (node (lf 8191327264458147414166) (lf 882780300735184904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023663) (lf 107214866743354))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116999922857476160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532497) (lf 981890278326222912) (lf 532497) (lf 532497)) (node (lf 14564376788) (lf 936823496263729160) (lf 14564376788) (lf 14564376788)) (lf 2105473)) (node (node (lf 9731956871) (lf 8855256889685120040976) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311931) (lf 107758515421196) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 7748515297854340235284) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 6107144219) (lf 9298023790048298139676) (lf 6107144219) (lf 6107144219)) (node (lf 7046995977) (lf 129755190755364) (lf 7046995977) (lf 7046995977)) (node (lf 16175194319) (lf 7674728333653995716650) (lf 16175194319) (lf 16175194319)) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 113256140750894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438002440724053245970) (lf 122610043633734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13872528070710259417144) (lf 954870334661230632))) (node (node (node (lf 1409359877) (lf 117658683703382) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 9298140914424935563348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 6979616780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 1204243) (lf 864783491727163416) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 134148203995148) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1062940778772611108) (lf 6778560549) (lf 6778560549)) (lf 3277139)) (node (node (lf 85837127537679366701088780) (lf 92365419561000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15906611403) (lf 122610043371558) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541456) (lf 936849884542795832) (lf 140753663541456) (lf 140753663541456)) (lf 878304191582781456)) (node (node (lf 57728185999399) (lf 113261912113206) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995624981) (lf 1099000918181838922) (lf 51132995624981) (lf 51132995624981)) (lf 8255135803) (lf 119859854393390))) (node (node (node (lf 11208351879) (lf 79167924404240) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 122604673400840) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 882808885621522444) (lf 139103053766869) (lf 139103053766869)) (lf 3424537)) (node (node (lf 1220629) (lf 16643981336) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1004423673115541524) (lf 565315) (lf 565315)) (node (lf 7047274537) (lf 118759872757796) (lf 7047274537) (lf 7047274537)) (lf 3408225)) (node (node (lf 778263) (lf 8855301938875533361192) (lf 778263) (lf 778263)) (node (lf 100949364644900102929465358) (lf 97863514972210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 1098997069488488516) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 113262784528408)) (node (node (lf 1053944578863022218) (lf 12885688384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134704470319253) (lf 1099008066416705644) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672658419772) (lf 14227767363))) (node (node (node (lf 2885787659) (lf 79171280027664) (lf 2885787659) (lf 2885787659)) (node (lf 136352328261800) (lf 1004418174752014344) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827023) (lf 118760543928332) (lf 1827023) (lf 1827023)) (lf 3178801)) (node (node (lf 3691192343) (lf 10469359644) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768159698950) (lf 108858027065380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389533805) (lf 114356189265956) (lf 8389533805) (lf 8389533805)) (lf 3482023)) (node (node (lf 2214830105) (lf 16912449582) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 1004413780731969604) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 118761215295568) (lf 2023543) (lf 2023543)) (lf 13087506460)) (node (node (lf 7315169293) (lf 138553095848026) (lf 7315169293) (lf 7315169293)) (node (lf 12618104422856248672278) (lf 7231871349203642138632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1007711) (lf 954870335600754742)))) (node (node (node (node (lf 1335429) (lf 113262784675918) (lf 1335429) (lf 1335429)) (node (lf 7583834153) (lf 954876377143345230) (lf 7583834153) (lf 7583834153)) (node (lf 16644776148) (lf 1062930883167813644) (lf 16644776148) (lf 16644776148)) (lf 8658067521)) (node (node (lf 927820697673220230) (lf 9150449830861283524624) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362575901) (lf 111057050353676) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 7748524305053594992660) (lf 1925283) (lf 1925283)) (lf 3244363)) (node (node (lf 12550643867) (lf 9150539909450900865052) (lf 12550643867) (lf 12550643867)) (node (lf 12175256455500754599946) (lf 134155384815652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211025) (lf 8707755008982864412714) (lf 7584211025) (lf 7584211025)) (lf 3408255)) (node (node (lf 100616656707719) (lf 1080980466318344238) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605092925651) (lf 1098987168514752575) (lf 133605092925651) (lf 133605092925651)) (lf 141303956283609) (lf 1080971124227833896))) (node (node (node (lf 4630618117) (lf 119857706958938) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407757334) (lf 9298276022413756923988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1062940778772611084) (lf 53332555816989) (lf 53332555816989)) (lf 3285391)) (node (node (lf 3422773267) (lf 1134999473395925016) (lf 3422773267) (lf 3422773267)) (node (lf 1581247) (lf 860278798225293332) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 891806189405683748) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 85837127663781805736230924) (lf 116559507521576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906611397) (lf 1099000915765919782) (lf 15906611397) (lf 15906611397)) (node (lf 7852679219) (lf 972886384317087812) (lf 7852679219) (lf 7852679219)) (lf 981891930814890000)) (node (node (lf 57728185999397) (lf 12214599734) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045637) (lf 990907373118521426) (lf 64327672045637) (lf 64327672045637)) (lf 16846315707) (lf 131954482479150))) (node (node (node (lf 13356032135) (lf 1080943082922508304) (lf 13356032135) (lf 13356032135)) (node (lf 35737953443865) (lf 122604673597448) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 945859281344233484) (lf 16980353237) (lf 16980353237)) (lf 3522845)) (node (node (lf 10182981044251920580612) (lf 1080969471201902616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 105014500835364) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 891820483057057828) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 1319055) (lf 8043735271623384268840) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 1004411580903374904) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 972891882009526342) (lf 139104933028083) (lf 139104933028083)) (lf 10939531288)) (node (node (lf 892971) (lf 116562057658446) (lf 892971) (lf 892971)) (node (lf 134704738771141) (lf 882780298318807048) (lf 134704738771141) (lf 134704738771141)) (lf 139105067245757) (lf 786467))) (node (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 74773770788872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 1062963868517138444) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 14429642899) (lf 1080949679992455196) (lf 14429642899) (lf 14429642899)) (node (lf 963883583311200390) (lf 122609103093796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 120960775323684) (lf 16980484331) (lf 16980484331)) (lf 3252619)) (node (node (lf 6509830169) (lf 1080963973643681838) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192721) (lf 118760409915460) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 1098999269853921372) (lf 16712130803) (lf 16712130803)) (lf 981891931620196380)) (node (node (lf 385065) (lf 136355548954736) (lf 385065) (lf 385065)) (node (lf 119311441748119) (lf 7231889363602151653384) (lf 119311441748119) (lf 119311441748119)) (lf 2105591) (lf 1116999922186387510)))) (node (node (node (node (lf 1335431) (lf 981901273039798307) (lf 1335431) (lf 1335431)) (node (lf 11289920815357025861650) (lf 9150566958536455831630) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 103358119837708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969249)) (node (node (lf 114908697059465) (lf 954842292282884112) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115557187741) (lf 14496292876) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 8117513229723985657876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 12550627467) (lf 9150566931048665137180) (lf 12550627467) (lf 12550627467)) (node (lf 15772278987) (lf 1004403883113906214) (lf 15772278987) (lf 15772278987)) (node (lf 7584161873) (lf 9003001993354556440618) (lf 7584161873) (lf 7584161873)) (lf 756694357259911184)) (node (node (lf 8486322021408760414342) (lf 131948912312366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092909203) (lf 118760812568650) (lf 133605092909203) (lf 133605092909203)) (lf 1153058410315284664) (lf 107214597963822))) (node (node (node (lf 10000343173) (lf 1135026965952036954) (lf 10000343173) (lf 10000343173)) (node (lf 135801968418983) (lf 1080983764853325914) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 891806189405683724) (lf 68725987057749) (lf 68725987057749)) (lf 3178765)) (node (node (lf 10403094675) (lf 136347495284760) (lf 10403094675) (lf 10403094675)) (node (lf 96718788228421268288241696) (lf 909808494965243924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 1062942977795899428) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 990895282853224602) (lf 136350717116456) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 129757137731786) (lf 1099000916034355242) (lf 129757137731786) (lf 129757137731786)) (node (lf 16443662547) (lf 8117477227315245695044) (lf 16443662547) (lf 16443662547)) (lf 107213658325016)) (node (node (lf 12349415590) (lf 105565599039546) (lf 12349415590) (lf 12349415590)) (node (lf 121510599237843) (lf 120960775348316) (lf 121510599237843) (lf 121510599237843)) (lf 9298289549712696230074) (lf 13087719478))) (node (node (node (lf 2751668233) (lf 756683905322778640) (lf 2751668233) (lf 2751668233)) (node (lf 106115288719529) (lf 882780300131205128) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135028616763703452) (lf 1062952873400696844) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3178789)) (node (node (lf 117108525670533) (lf 1135020364117164056) (lf 117108525670533) (lf 117108525670533)) (node (lf 11953940565910645915652) (lf 122607492284452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 990899676335603748) (lf 16040960235) (lf 16040960235)) (lf 3309923)) (node (node (lf 1269903) (lf 12482723886) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297806) (lf 101162049855544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 118760544206918) (lf 139104933028053) (lf 139104933028053)) (lf 138551552344088)) (node (node (lf 499749) (lf 136353267253326) (lf 499749) (lf 499749)) (node (lf 134704470204565) (lf 747672307484622856) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527037) (lf 16107044899))) (node (node (node (lf 9887580933094851559428) (lf 117657408552976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399583387) (lf 12818087948) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 129749620686860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 963870385950048390) (lf 113260167282716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5436399685) (lf 122609640030244) (lf 5436399685) (lf 5436399685)) (node (lf 1135039063399416036) (lf 129749620686884) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3449251)) (node (node (lf 12953329821) (lf 1116994970222805038) (lf 12953329821) (lf 12953329821)) (node (lf 132505178595473) (lf 107759119622212) (lf 132505178595473) (lf 132505178595473)) (lf 16577880247) (lf 1135014318951071772)) (node (node (lf 4362461225) (lf 1080963973644025910) (lf 4362461225) (lf 4362461225)) (node (lf 135804116164807) (lf 7305793433487435923464) (lf 135804116164807) (lf 135804116164807)) (lf 2056439) (lf 954870335869190202)))) (node (node (node (node (lf 1597587) (lf 116561319559252) (lf 1597587) (lf 1597587)) (node (lf 837769598262853778) (lf 8043744303011894837332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 114354578292748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050817)) (node (node (lf 114358941237384) (lf 9150666003643397701648) (lf 114358941237384) (lf 114358941237384)) (node (lf 138551351550138) (lf 6980100108) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258149) (lf 765703198936973348) (lf 7047258149) (lf 7047258149)) (lf 3211601)) (node (node (lf 51129237069845) (lf 11274666024) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027415749) (lf 936853736994242598) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011731837136) (lf 7674728341350577111096) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 10939924496)) (node (node (lf 57727112241189) (lf 1135039055815114798) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 111057654505546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615707) (lf 113260637044782))) (node (node (node (lf 2617319431) (lf 138549404860512) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 122607492390962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 1062942977795899404) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3277077)) (node (node (lf 14161207443) (lf 14227767320) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231151800) (lf 1004418175557320724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 891816085010481188) (lf 16577781959) (lf 16577781959)) (lf 3277149)) (node (node (lf 221207) (lf 9150404808059149271080) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 1004413779524010034) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 972892981386952772) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597464)) (node (node (lf 3959808043) (lf 131953878499386) (lf 3959808043) (lf 3959808043)) (node (lf 121510330785989) (lf 129756868477023) (lf 121510330785989) (lf 121510330785989)) (lf 68727329366109) (lf 13825064995))) (node (node (node (lf 92368171745412) (lf 9664053264) (lf 92368171745412) (lf 92368171745412)) (node (lf 105565532897448) (lf 909801897895477256) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 990899676335603724) (lf 778327) (lf 778327)) (lf 3162407)) (node (node (lf 116558232961156) (lf 136347495694360) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 118760543928356) (lf 16040943787) (lf 16040943787)) (lf 3260781)) (node (node (lf 1826967) (lf 14362001454) (lf 1826967) (lf 1826967)) (node (lf 6510223439) (lf 1004413780195098684) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982863572) (lf 9002956974950468698186) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 107212853067804)) (node (node (lf 892989) (lf 138552693194836) (lf 892989) (lf 892989)) (node (lf 9002984002601856041108) (lf 891787497707962376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1056891) (lf 16912769148))) (node (node (node (lf 5301723147) (lf 136349106503696) (lf 5301723147) (lf 5301723147)) (node (lf 9224227824150620029082) (lf 105014769303564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 118757188206612) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 10330428900450345598984) (lf 131951865233436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5436399625) (lf 122610311200804) (lf 5436399625) (lf 5436399625)) (node (lf 7449960527) (lf 972880885014036522) (lf 7449960527) (lf 7449960527)) (lf 3375485)) (node (node (lf 417827) (lf 1080969471201902638) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 1004413780866187334) (lf 50033618231379) (lf 50033618231379)) (lf 2039929) (lf 878301994170105896)) (node (node (lf 7583686673) (lf 927847082797678656) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571222) (lf 7674737322161552801800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023647) (lf 1080971125435793466))))))
set_option maxRecDepth 524288 in
private def p18551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35de18a84249ae7046c2da842491a3032c094471381120282388cda902551c3e2798d828e1b13cc291470b820a04aa381c24101fd035e06b81348e031b842f546fd8b961bee37086c68def1b5436246ef879a0372375c6330d891b9e283835888ef1b6c23b46cf887636ca061c0c30a7a0892361c18111a11ad622d8d8a8c1f15a435a446d8c2611b220bc24d1aed093e22e84168497092c12742a7854e183a35cc0331b3111be0bd8d9686270b2c189422f88b611ba10bc2ab045d06360be818c83db0ab40f6418782f6061a0bfc17f042d1a061538d72856f0a9c15b42d7858e0b5a1c3c2cd070d0b9e16482e6870b0b341c2438b859a0e2a20cc45d08310d1e23083468ca31a04328467f8d0219fa338c6810ce1052636781488c9b1b3c326469d8d9e1a7233cc6cf0d7119263678648800f19e4003465d8cf2197231cc6790c7119ae33c866a8d831b0c36046a98d861aa2372c6e70dc91a6e373869a8d631bdc35846e18e061c0235bc7030d6d19d638186748dab1c3436a46338e1a18ca34bc70d0d2d19ce38686728cdb1c3433646db8dc21baa35fc6e10d7d1af637786bc8d1f1bbc347469f8dfa1a7a369c6fb0da5189e37d86268d431bec35045eb8e1e17aa36cc7130bd51b5e38885ea8dab1c2c2f544d58db6135223bc6d508ed1b4e36984768cab1b6423b46538dae11da0a4c6530291194632a81488c6719440a440078c66001a316c62d000d18a631480068c4f189c003426d855209b2137c2a904dd09c6154827087cf117c1f343e988be0fa21a4c46106910c3e165830e86230b2c188430d85960c321c4c2cd071136ce22d846c88d3116c234446b88b611aa64ac463192927d60b989f485bb0b3c16e40e388c6038a69ec2af1a7932060c08c808b570ac42d54dab8a7a36aa251c2c7094536560228d949b4b118c6d2435b88ce0d6a0e0c183038107160c181c48387060c0e1441f88c6107a18ec2d306390d56233835486a7119c1a9435988ce0d6211cc2b3047108f6159823c847f0acc11f439985aa0e62141c2b1050509f6158827c832f06040cb41998302066210fc185043d088e0c28222873f0b541cf439b85aa0e6a0c9c18103250bce16882f288071194201440188ca10021ffc46507fd08ee159823a9af70ac46bd4227830a089a110c185044108960c28224838f060c0e342f585a20bd2178c2d105e10bb616882ec85df0b44177439d85aa0e721fdc46507f50ff623283fc857f0abc15f42c1855e0b0215ec2af057935f62838d7c884f118c213442388c6108a210c46308411096231842499130b446444c7d85aa31f26d0c1771b6536760c28d9c9b230acc6c84d3f83de2592023c0a3008e065266bc0fd19a71b24323c6f70c8d1ace36786b28cdf1bdc33744c18982165a64ac11901c5322602784c305e931ee2438019032927d622d861908d925264a483ad075232224a4cc95076a34fa35ac61308be105c1bf86b50d6e1c3438186c50d5e11b409d83e6919b184c21c825102d21b44094864f8d02193a20bc1090b4e0dfc20b43b18762334c63d83a719ad11c622d847085bb00e416e48cb8a0a140c24b48a58d921bd637b86f484a3116c0b4843908d9092e1258251114e091c452425184a6093449d424b84aa092c12888ca849f093c466493f85aa0b3c1ef48d18c3a368425e849684ff0ac413f424f91a2093c122893e91a3252412489f4919b2334456824311a136f667583a319a933b623284089903010c0cb4c7d88c611941cc44bd898212f4302421582fe08522d5c5ab04fd0ec61d88c7d074632021d8c3b1075633b26d0c61d1b4134f630f82c09a6b34d469c833f1a790a0615882809a8b36f46a283011a5d36f618382fb1aad36ee6dd8dbd134a094c4d94dbd848a09344e54dbb918e22e412388ba9b730ac429a853905051a1e36186868c831b0c3204db78952175c2ae4db58796157a6ccc2c70242128c6cc86890c8719e43214db3853a36c630f82c28c1f183c15b4daf82f20b0a334c2d108ce119417a40a58df619a204fc0a5029e027a6d6c089013936ae061839e845b0aac1164da98d8e192e381864a832b06040ca42c5855e188c12c82c49b4f0abc1624da58b5a0e4c2114da38cfa1b3636786cc8b670ac42d98da18a0618126cfc463056216d43024d9d8a7a030c1114d9b82f2026a6ccc3b5015203426cbc49f030d1ab6356870d0c89365623f847905e1364e13b81649b2315f407a823a8d1b1a3437d86829b1f004c005805c8947128c01983b505ad36361d680ab01a1362e0b4814908da194438686c49b13034431fc6590dc218fa6c3c0ff0b0e361632486cf0df1360e1b985070a4935de15580e70ad608bc2c3866d0e1a1bc2071c5a908450376071800d01b9018e03181db03b22f52031cbc903c22f8a030c06300120182294c6a701b1148e29185f10a511a9e05b80b502c919860c28d7686af119c1ab46358c6a1982345c6fb0d1918be31786a68c5718ac34546dd8d1e1bbc35246938d1a1bec36e46318c621a4a32fc6fb0cbd360616782dc9aff1b2c31dc6e70c750b0e15782c29afb118c1b9831506ad35ee14b8177058535e6339870d0dfd159602c805b0041157e2b2847d0abd30fe0ed81d9039230fa679ccf303c2308a6bbc0b90a72088a6bac2f9060e3002025c047009605926b9c173056d) (ReplayFast.packedGroup 6 0x11942318e3a91831194231846705da0bbc24180130639198623188c08c6b165c20644c989e61482188c3790a4d00fe232846308ce2ef453584c509920c24183830117522dc45c38c8905de0bb4593803d00260054241848502fa0c741cf8b99175a0ca419582cb17722f0454c8411099e009403483110d2a18c431a80070ca600fc05580b30a5a08a45618b450cc22f0a719ce3315413906021805e9c7b11942318e3c9c7f14dc63e4e3d81760e6a71dc2d51b5538e62328e378afe103253eca8d191229f271ac04505dd38ce232846705f22a3418382ef008a291a718c60d0b9938be0c081b69c5b116c21b854508da22942c14e0988ea0e22592c6a10c792c662d4841e960f0714241819496030444213403f896e00fa343c643019d19ae2be8e088caf196c3438035094e0b5a10ac4a50a5e061c10a80a50cad14c60598531071119560bf866b0ca92bc6208838894a300d4528818695d716042a44a5194a2196a56fc06908220c42121ce2d048517d61dd8598848717d453b8b070486075456942439c52090a2facb2504862c6430181610bea05445808ae515be29dc195832506b22bc4575833f0a4e028428b809311252c961218b19164938b61218e2903b2072453f4e2b881a14b42bf85489c530ac41598b1183862c440e04de7808606626c2c13301b52cb66c280fc965716040a04b2987a61662245c48b0ab92c9658082f915c92c86014846e963f12940c3462b88c2020c0a446298c5618a2354c6a90cb52c661598b158986013c0cc463f806203e431f4b118906004c0cc4acf87d62abe02282f294f70fac2034a518d0e0b5a496c2b113e5090e1218ace919327240fd896284872c544968b110486066c15982af1652127c53d8b19006a11bc32c86db060e2c9452882610afe1644596852f0a920ed41d083a9155e2c8401b88c894f72cac594860302c217d40a8832b14f62c7c05085270126145c43e463f819e18fc2374b2b83b62caa6ddc031019e18fc0c348c98176037a460c8c3118210b44644b15836e090a4d2c4ad079e0b72496c24303360ac415982af044236746f3853916422abc59683ad006212940c386590db624b42bf82611b762c5212fc6db0cb1090e1598243055e269412f892a9c4f00ec6c0425f83ee2552121c2b3055e097c1214e25895a0b72496c2b10566088429585390a922cb2121c2af162a24b41218249117524b6451824512591b9e1bb86e69c470aa42d086d4872f121417883970805388631085209c3f16842e54d998106366270ec175026d386e08d85b5084537963068de49c330214043802084df04142d0826e9c2f05c41b584709c2b05e4708c25d1c21270614a81bf1381384e074856907cd38463118da68ce311c410b86710da11c460b48107085e1c446d940c1849a030210bc24d01ce15ac10b4e0f83c2076c6134e0d83c2076c60a4c45988a076465d4cf399ee076463b4c7599e6076c0ec8c749c17139c2e64e0981ea100a37ec59f0df9381e0b780fe9c0b15a42c140c181ce37f205fc0c1017e0592701c3ef07c1380601b80da9bff002c009805e9bfb184c669c16f19a537ee158810f02c937e608782809b2f005400b8019002605d42b28d969bef17b429340d788a2035c06a80209beb13740e247098632046c38482809be70e341ff46eb88b603a437584708a7714ec08a821e9be312a42ae403f807e06326f7c05301fd14ee6ce853b044137b62cf85ca93df27bc094453b8a76108a6f5c03700b91a6e34d86ca81ab042c06a81349bd310dc0b78de49bcf02e410f4de59b661bec2e4498b80fa01ec4c54de38aba0f8237ec60d0df9109616a82d308410c6618c81190849378618a8de09ba3374434c4de18bda17c46e2c4251b7f055c1ab464f8c9e04aa4f7c64d0ced198e33a86629397193c2e4487f82ae10920a0cdc510fe05046df89ef1b5e272a6efc6fb1b6535de2d48d769bbb071404280a08e1307140e084e30e11376e35b86c692cb259443f4dd98d8a11c26d7c6251b5d375e085810d0ac9231e08288c69bab014407f4dcf8216043401048c7851a231a6d8c1791b61366628083469b0705dc4f5c6250585275e022805c92cb07fc4b249c1820a231e2d08270828327041ae8141118e05d4050808913ae0d7c4f549f389ba070a4e0c9c11397272c0f889649383050414b89c1118e05d44f980a112ca02140df81c1196230e60ec8c3893e7373c1bc88c793d6360c46349b38c4a149a463c87f13d6231c6cc4937837e09c2463cdcf028224dc14e862502ee369c4f9824104ae231c30689b29ba71b5c6e8c6b107d1373e6df89ee9b9b139419c49b39366039c6e3c17100a6334e2388cd301fd05060a08dbf13de371c6e5c4f31b930de42914dc790fe37160f989649a7f19f436684709203020c1a4422f86de11c20a0c9f3120227ac1528dbf13de231c0a0887f06f234fc6df89ef126e231c0a0887f087618340b4822f0d92191c31281791b4e095c4d98241118e039c0b480ff1b87014404f4dc18b6a109a0a0c43b0c1a0dac03a8169050a08bc36386cb0c9618ec095814100a602526dfc1f512c936664e581fb12c908762d7821c9b2f021c051421d82260874141470982361092327c64f0e11362e02181949b070dac43f4d3f82f21c4c1af89d68dfb1bf411749379a7e24da20cc59f0831)) (q (ReplayFast.packedGroup 6 0x14f420940b99c8a2ba40ec80b889a32754262c35f13d112d62328463014e02ac1cf8388896713342a444b19c7e0eec1e344af92a60d7c4a6441388ca119c209447384be061a221c031019d104e59e8c8916250e262328467164632245c2438388ca119c52e8c8914a50e061e9840685cb119423382ec859711942338b4f19122c5a09bc1b1164102e6232846714f902c60da8c80813b16441e98cec80ef38cc544402d800629d2012c2f916e1000e00181d9004a0c941908913005a2b8a012c02503b2000c71d81d515a900964898003159623045c682f9178200945bd400383b2000a01fc3cd0101000e00181e1161600fc1978ae2807f244c196802d860e0be41818b811c8a298a003cad119122ba2001c913000e000c5638ab9005a2acc01f8ab51c8a0c1c525403f85f22aca016cacd12262b0c24d802d157e14b41d2803f013a2ad425a8076813b119423382ed095e01de05c832b099e2b2a01fcabb05fa2ad47228309149500b623284630772392a001c00705ca000c03b803f004a390c48985f30bfe165422c846308ce290c5e18bad082228e450b8835005a133c1af8bc106562ea201fc2e5000e000c03b8e43122602c404e8bc309362eb429683a11226131426680b9007e133c7228bc1170e0cac075c2fd175102765e185fb0be6118c5d683a50822027419585db144e2f0205dcbc30b022d52058c57f07a233b203bcb99004b0f44040400385ca001c48980bb1c7a0094163849d005e000c03b8b95174e0e8c29682d70d0602c4369817b15dd02c62328467096e12d458e8c8916fd01de489849d01620c1c03b40b1805e0e8c56f868d05ad01de4898e3d00ed000e1728007017600944898e3d00060c1c03bca671c8a0be45c2400385ca001c05d80251226000c530800700060b9405d80251226391417c8b7e80070b9400380bb004a00bc489849d07460b5c34186a10cbe11d423985f308ca054c0ac85ff09a6104455083890006029c03b8b3716922c3c1838a73006e10342cb838301b22cbc09b819f031a09cc114821e80ef076423a800705ca02ec01283a3005e244c24e82d70d061a84208838901620e1407580a70d1601a418786850d7e1b6c344863908b20b2c01b8e390a8e16f406c811d00ee11041b3807d02e211c43628a3d0c650b2e00382e5017600940bec913060e293a012c02516cd02e620882cb15be1a44318862f0ca600141c4403d963632245b1402d874a1044296849b05962b7c34886310db618bc3298547070a0e2425884b3096a16ec2de80eb1ba500965be8e3d16da0e9448980690be617fc03f8597004a2d8c18084b514b20e0c58d817d008200f459d802d070100f61c18b1b006e01a40a981590172036408e81370826087c01e802d805a2b8a01ec22904b601840488ae300ee067c31b865f0319009671e8b6d00d211940a9815908ce322417682ef16361214004803d002a01140be8a59004a0e0459d822501b204dc209c27315c60744598438185962a84059862c81772dc42ff80070be616541728913093a00bc1c082d70d1219745e180bb0b022d542098afb033e11ba209c913078e2c9c1c1830114d50f1e2328467164e32245c34383806e06d47204381875e2f0a1a3c46508ce2cbc6448b9081772f0c017849d0bf617cc23183af05ae1a1436d80bb07b22894515842d085e151c517890f0a5614bc29685dd05362c145a040bb875e1274232846301760e7c295854885cb076457f407f88ca1032003c3c712262ab444a800701022ee2003c00700fe0e8c056c08116e101fe71f8465080e2eb2003c07f1c7e001c20880ac824b137427b40079c7e001c056c1d915ed001e19c807f02a6056423180ad000e04dc5ae81251215001e2318465143e205c2338a0d095201a416585d715c6158c01684850a722cec55080b30d56001c01e82e50cd22d8a056c46708c6283451183390952139403f80690a82054c0ac8459093a00bc16b86830d121a1434586a10c721afc56f8aa108ea13441c480ad01620d1c485844300ee04dc2dc860d00fa05c414285c70ac61c1c29c8a3f02910d1e2318a2306720474092843b1222175c0ec8adc80ff38fc5ca8b9d16ce127401783a305ae1a0c3508dcd174612a4199807f0a622cfc29c8b330ac501fe1ae8b9d1c7e2e541d18ba3005e127416b8683059a1194233841316be2884507881b07020e0c03f8e5116fe12d417286d30c4e13fc03383470d3a1352728c46508ce0bbc0228a61860e29825afcb9d085a277c599c5d716be078c5774895895a389a04ec41102c6054c2318467141a288c5d4833f06ce2e1c04e8894955b020456143c7878e07645564aa1882214c21e3c3d31772244c1d083d7078e0f4c5508b33173239440e88ae29ca3134c24e802f05ae1a0c3458adf03922bda582c0b904492a861e383d70742244c0a9815908c607645718aff15ee2bbc24e802f05ae104434186a10a622b5c29c80b9044a09cc09b8add024a23ea489cb0515412426208890905c2244a316c62f0c59393e45285869c7b0ef471e4e4d88ca38de71b8548813b391404e4a278b7e289a725c39b18fa3926006847d1b01391e1e18e3e9c8b11942338e349c870f1471e4b0583b22c12488c4631222289c2178a2c9c77118c233807109c60c72343c6870d110206232840680ff01fc0408626977b) (ReplayFast.packedGroup 6 0x70c0588198911b285c3718b1b0342223402c81cf08f611e42f885fd036e070c0cc82731b220bcc51584ad0c6a31d255ac40f081a0edc2014911822615920d0cb1b0dc617c455a81cf15aa244459081a115a1227e4ce81f3113d2bae0a08849049a21b256ace0d19752b465758934959705044d8824d118922364468209041607d44314a0d9392253610481f512b11c4e5068cf6839f073c56846e3942e11ec23c87130dc60ae44a68a5d88f611e452e80a08dc71c4c23d8479129a1b8c4e4471396361c4c5658a1108f62b5412e8a2b18ea0b642074ad59b1e071456a888c95972c6c565889105fa0c0c591804500ba00e45938cda8e271c4c5898b1c965f043408b82a294572c8c44882f914562c9e0f08c189647306c0f08ce29643329c0f08c1090bb217410581f5040a215a389ca17163a24a423d84790a1a0ae43894b1d80c22c6a494caeb12512c6e56f8b17813e2c4e23d847912992c161808c1a9577046c14149299576251c0f8892895e3013c0ca4aef97ae06945f04a0194020d7c5044aeb840a07d4104892295bf21f456ec20b03ea217a56ac8910a262b4665b81cd18512b3650c81cf83c2073c6094acb99d2078460f4ac78ad6224a464cc091aea2fea434c2e118052176464885d03de21a2464c1f3040624a243ec8c910f92afe02683f305e527264e481f112c523260f98962911b232444681f110d12aee10081ef12fd2ae62658a3c956b292c0304aad99e206946514a5382e60d7c5294aa18c2605bc2384a2b99ee28ac6714a6188f611e453046e3954214543714aa199ee145c6744a1999ee28645f146e38a26339a13ac6110dc508860b68a52817b180c3008223044209d405e816494fb05cc51e4a7599ae11c2533c17314a5298e0ad809a94c3028c52ec0890a191a064fa8da30d01294e30c8d3f0d01292e0bc8da69487169c37b4a3f889e176a51ece4f08e128be2b58586914b229423846e38ad6146628c85870dea1b8a372c6cb0dca1462515c2f919b5289e2658140944b052c0ab809a943f0114178434b8696151a50cc30119c5285e50b81df03ba30a250bcc1703c23332508c34b1b29244623d84791221283666d830717c525361ba850c9223065400981c484ff09f413f806f0389243e0d28ca0921717e46fb46eb82de1baa484c49b15d522561bc809e813b10ac04e48938c1238b237ec42d0df922467078cf2906b182c70547098c1a37a22dac5b50e110dae1b58dc690370de4389468d83e61a3225ac169096904ae217812a902f00c40c34215874e0852315c2ad0c5511b622d846c8f0318946d3418f81e2063a137c28d04dd1d2e2258d768d03186434046e781121b9a3a4cd1303d633e238bc14b02ae0282388c7c106be1f42369c2fd0606333a34ec1f103de1e02346c1ef0e2d19a60c28183053e18fe152810f050518e62248638845b15ac1164639871a18de08884228c5b00e402e45c78bfa17e429f88ca872f005407783968b7b16f42e3836306da28622e3c5bd11220d8444d45bd86d60da41af88928a8f12ec1784531809205920c7c18f047913fe2de84ff0a8e0c0429844ff8b7a13fc5fc82fd17f916f62e385470b7a14c22e3c4ff17ed16f62a383091a5514c62988d3a8a8f0c142a345bb85f20c0c66e4547860e0bec6a8453186120bfc69944ff89fe301c17c8bfe89ff0c0c17b8c0289ab119c0448164896b10bc6d944b18e921d2c24b44138d7a1a921e3c8f51386032c45d439b8a4e06e428281988713142424b43838bf20d5a1c0c61b0b290b2e0bc80a0858305dc160412b820e00a204ec24f1bb611aa014c169025500963098e04800f001c0a98159013a00947238a99175a000c0638029059604d40018bb902421194231846701d60c7c4848b98859718042f9846707aa0c8c197832917322f0428f8ba9067e1444508421581562bc2012c09d004a001a0f1c0ab01522d020d8c46508c602e629b839e813b119404e83810059027605c809d042a2dec571849f09aa2db40d8802901562a240f18b5d0bae0b2c1a3c0311b12061a165c463023a04845ba83cb08ad085604e80b903b62b8a0d8c09d017206b457140b9879e0202058c273047502b63098710807b10447048ade8053001c17c83a1015a38fc01e8029000e2db41d38b7505fa2da419681db16f502b601e803100520e84003846508c6027458d8b7d075a2db416a8dab073631f459d80a7090a0c0452c80ad016208a40d68214815b2df42f985ff0b2e2cac5a6409d85f2001a01ec029007a2b8c1da8b0e807b00f401483a1000e38fc17c8b6c807b00a41d083ab015900a61d0802908fa12b463e803d161e0eb457b403d80520e8423e8c7d095a12ac01e83ad013900a61d082dd0051027655481e7178d00f654a81e7176900a600383a1060202045354007805211942338006805313fc01e8389013a0d1c29680b9070600a40d8849f08ca0e841e381870cb21b6c71b409d81720e0c0d882cb005a14c41e383d3013a06f449742cb8a6202e41c181b1096a18fc16583c700ff164403f403d807a12c41a3403d88ca118c16a8dab0826151c2dd83a1076a0e6c63e8e49007916ee05c838303622c8432c86db078e14bc24f8e4c8a8f00b471e83c6807b1194233803c8a630e8427fc081078d002617780091b0113561dd8e3e896b02ac05484b50712))) (q (q (ReplayFast.packedGroup 6 0x17f407a823f0a7a103c1ff45e18bc21002515c37d14550dae073836a96bf0bc43354b5d82021ad25a4c15505052cfe0ba8b2d81120dd4050489382de224a58ec4d709ed2c6e0c08185047104a60b38db30d921b1c323864b025203f24f7c26f051a04144f74b1784ae292a1c4c50b07112ab610d823a94c318242a285828c6f0e4c31b45878996161a52ec3930a7d28ae2a0853e81e70ffc1fd80f305e1268616a82d107f514f60c282d50a7a125a10fc21f0a7d161e1238a2e836703fc0d98586933705bc0658cd704a1250e67082fb19b117861c7840e8b132ab40d6819d19f516162c485e10b0922e645c8982840308040f781f112851c2e38581f312f9262e0f9887092ef13c46e4497386ba11a2014c02908d503be20080ef07f525c603681c492d3103c63a4925881a31d2487c42702aa100a2b6c98d06be266a076c0ed0ad922fe2a288be917326042a28978840325e41008924911b0a445334877911a07bc43b488d92fa080449342a78522094c153439b8146021c1cd422184a60882445c88b040207bc459488b914207c4453487783e225122b6c2e10ada25c2431c1ad033a2faa42cc60d19a5215e2ce884b83161952185cd271a460be468f42758772100a058c30b1095010e13a80b10a46010c1bc80b09097339c0ce8cf8808f362c023430b835a243a0d1c1b3034606ac65241cf987e073a021c043061621c40f8885e8bcb05bc44985450bca1c22385c88b0aab07c44334349908e07c4425430b8086081c0f98958808702c442c8042812b2cb42c140438e16025405882050a0e17c427c85fd09e221ec4248873008605bc041814110b61b2436286b10d2e15546cc834910ee0c2c16f88631b4e053442b840090c705bc42d86c90dea184c120825710da03041808a2e8e17217c04ac0b110b207cc45881f312c202c410281f30a0e17c43858d831af636840bb82851b4e3844120825710c6262c4bb80951341218e02981f3018237f44b98969028a0252385c0b10a0e218c0a0804381620814278850708f217c4385825d1c2212b415f814d037a06dc50f8043187e28aa431c05303e6184c473895b00ea223242dc61308e121661ae84f10a45215e201840f156a0ee419c46cb8d96215c10081ef10c5215e365885703e2216a365c203040e07cc491463b81ea08fa04ac5a100a605ac3068cd31c2e04fc36286cb0ce618ec13881cd012909d627880b0840b081410181ef10bd081642c81f3123d04e60b386090876377c71840b1827223142f88a0d14ba08145258257048202c4254870b0272139427c88b9118609d40a04a5d841604e442443e781da0f9a102c139040a07d4450427586d209d2508c8ff019627724ffccb9039a30aa4b6c20505cf07d448f40299b5200a209cc2e7027221f2442c885182a0724618488583b20734654439d839a306213ac4cb04e90b9e09c82e710b904e609c8a0c85cf283405884a905ce0e744b2870b8be217f412e8596873b02c427282e709f2132c372839c8c930da4530439d841607d443342e7941a0b9c70a814085cf07d430885f1141a292c12b82e70482014405884e509f2132c372870b01ce15ac517839d0df20d7432480ff02ce2cfc476470b89f2132c37281f512d91b961b486e485cf283405881bd04ba2c5c2728257037206244b284f905ce082c44283690e1525c66e88348911b01f444648cf83ae077461148c981d21554356c6ad01fd0a4e21d82930d011b960b786e4906b07646364519818e0f821cec6110a3103be077839c8e1705bc53046718b76072468582f91a0d16ee2dd8cd08aab03a42aa464f81ce08b2314c21304590a260b482890e1512de30984b68aab0b84286c56907d112de0b7867088ef185c238441788ee152a19ecd4511910b9e265841682f70c1c1808cce81632b7c058847b08f214340bd817906ea29720bdc17b03ea0824459417b919e07c445a40bd806a0b5a058c835016207640ed817b15be193c23e847b08f2180c30085f10a1a0cf40448b1b00b2016c0da855502f2095c16180bd185e31dc61f8a5d188612dc0e181c5142235ec08b8065003631ac06c816501ee0b240208c0f07ca00c4054862905cd15562aa89c8906b17c456f8a4b141915562aa883512e2193c104825d138d1a9e35380f692e302c40ec81db144e31da4a6c36113fd20d62aa864f106a09744a648358aaa193c0588adf1692095c12081f503b2076c27c8835037201444b8835d163925c60b7861719a62984073897094c3132c372483588f611e42868179036a0dd45304555841207d405881d715be17c42fe8a4b16ba165c2a085590aaa25f410481f51306182c0b78369106a1bec238483592f2260c21b883496bb02c456f8b5d0be2292c10481f512f92d762f88a4b1693076c27c816f06d21b9410481f509962602372c6170dca11c25a0c61919a52cfe0ba8a5c967b185c1b48cd2966f039c30b8cd29667103c1c6840c877b0ef42014b2381ea08f2590cbcb186e0c0461e4b1d98ee145c63744178c22105a589c035030d2b5663b8bd5060231aa568c2bf1b4e05dc151488d82e211c46bf80948c9f2174494813982f22c4c52e412f820e193c6f6412d825a04e40974129827e04a2371c1db03b2315a0d0c66f045902c62f88a170dc62c6c0d0888d1b4e05340e781b7008711ec23c85fd0086) (ReplayFast.packedGroup 6 0x118404188cb0ad6039c29580ed012a160c37c86f10de618ac08186e1023e13a42e640ed872e276c3e887d5119614ac073850713a6020c23081670f9e1f4c30484f90a82150c08186450de203fc5178309060203b448089e10d320e3c33786290b8d044e2f881ef162e24ca064c1f310f502be052864913d10296052861302de01f432485f109f2032428185070a0a044c0bc8a4b1b5e090414280af054604a40ca89b513b206ce2b580e706be28f4669847106022e9a0cac5070c2605bc22d82ad09f217940d9819517461ed43dc87110ad6168437b8470832b184c22d87b70f8606543dd41b38c26116c4d489bb139e06562b5835f1c4637620a4c55f081e34540e48cf48253192403e80a50192140c2838505022636bc05782a303de17c458b89390be22c5c6d78285149609040bc85e50efa24bc3bd8ba2815f192406485030a0e14140898daf050a17c4525824103de010c2fc84f91af604a448182690c2605bc22d82ad0bca23e447b88f30ec61d943b08767010615ac07384970a5605246d986c90d8a19bc37a86d50c66085c3278a2f0b061674057818b093619520a4c429085a23ec08d8393084504a62f88d7b02f214142818b170eb21d6c0ca411383e6010c2fc85f109f2044c5688241040a095c440861302de116c0f982ad10a621bc43688730e3e1c8c2d0856b01ce2b1c04184970db221d40a48637021221e2089c1f30be235ec42940c98be223fc6bd899b00862c740e740a5823a184c03e81ef055a192402185f1014a05e452582c304820a8c09380c90a06141c0948263036614ac248811313be27644da808301ce041c4f3818f82362f5a083c42f020e1ad2089c5f90c260474151818f04d2049c142816f09f210ec6d986c90d8e191c33786e1040602b41088b2f02261b0a108c16f0bf208b41088282845b180c30081c5010a059404d80e51ba908461098d9d0c9e26b42228e1a815b10ec30980ad03c237b2101c16f0c2610ec6d986c90dea1b1422d89a90f8a1f1c4e7856b145e020c33641b38bf2141c0c785030366232a0c7c2ad030606143da87df031e1f020d9c2ad003a007c3f087b70f860714111818f8876039c0418b5d050504a628282410c2605bc2fc85fd04ae1df449c877b125e10ec4658db304361b245ce86b10dea24c40128a2b1c25043616a8e1b106d032608e85f102f20b0c1518269050a292c120861302de116c15684f90fb61f5c4f8893508762c5c6d9812913621b2436280c90ad6039c33786f50daa160c10b822d0b3616742a1884a814b04740f98649008617c42fe887d021a090457582bf1636081439182a3014a232a086c5070c2605bc22d81f3008613e444082050e3e1c8c439871d0e4210ec46580831b6614ac36486c50dea19cc4e0886f014a21b42b5866d145d02962f885fd04ae086c6d3814d047501f64b080a51b42239c052864900fa04341268954821b04342828503014a010c09387930f2a257451f8496821b19244b1407d808617c403e8a4b0482049c4b187930f2a04344ae417f85aa0b4c20f87a680fb258c28285070a06184c02185f10bfa081412b818f1b4e0afc0a68299047614f442f895b12ae0d9c03e82a9020a2d7c375895e814b25843248203014a05fc2f8817905860a145258241119a25740bc87930f2a2e8c47341a186f22e020cac49706f237740238b7e82ff17c402188ef163a35ec4cd81ce814b17c410181790586292c15a864912c6065408e82850482024432480430546098c0cd82110cce02944b0826902ce184c4b387930f2a255421d88cb01ce36cc094852b0d9203240bf81a0832b17c40bc82c31496090458b896112ce059c093895d0c26141408e80430bfa10ec48f87930f2a36cc0ca88cb0d92191c37a8b9d12be15a407481b2840719241018241049a17c415f8da702ee0534021887d12aa17f458d823b032b1e540ca82a284071924101896110be184c1b58954840717c44288ab90be2080c0bb8da70ebb095c1024203808617c42fe875f0eba080c46582571b4e0afc0a68aad0545214608e85f10bfa081412b8da7057e0534151823b04e62212101c8510406238255cc8ef10ba05dc12b8da692db265c4c781278c26049a324c20903ea25640a0864915ba25b46d081f511ce059c2f88b1703ea1844525824112aa25842b583691571192632481409337137c0e1464983ea25840b781f509f2259c2738648919b17944b3412782de10e446680cb04a2266c0ee86c7027e192c0934be38a8a270a1cbc60917c5087e1cb838f043d2f8e0b380cb0a8a0252380c59f0e012f5e2228da497ab111c1c9853b0a7d17862f084028c53039c3144bcb9c1a3112466c99b027e1f8a31bc4490c6d1f8e06588cc8e8b1d1412687e2978f151c29e84029773175c2b14bb586be0b842388ba78d3624025a4c01705e1215e041835f01d919b62c1849b0205043651f88ca820715ac07382ad0c12059c33686330daa085c116810310ad0256073856b0129042e22a8e1d021a042c361c565144908e630185f90c0217f446586c3030606145a441958436232a078c23b047203c40ca427f843609fa51fc5530bf217c451f4ba386f22e525cec0f5071e08fc578866a972b114404f80a10e2e035409a80371c312e060ad80a0947f13cc51f4b7f8bf217f410d8b49969208fa5bac5050a06)) (q (ReplayFast.packedGroup 6 0x1f4051888b02f2140c1bc8ddd0a0a011c2f88a4b1b5e098c064870d015d03261bc81790be217f46bd80d708a2028406a815b044a08fa057c04305462dfc45181ef0e721cec24b40ad916e07bc45640a3814601f445d81f11161028e07f8dcb01fe141c03e80a30ea61d5445b88d511be0d7c02188cb0be205e458b8daf1496140c282850706f237741cd805b143e06d43a486711b02028406b8e19043a0a8a051c04301fe05e403e80c9015a141c2fe837901ae11446cb80a10aba028c2a3815b015e038c39e8b94815b010c03e80ff1b5e0a8c46181790a060de46ee85070206029420680ad0141040e1af88bc819303fc1bc80ff02f2103c281850700fa37740a488c3117e235c1af80a480fb01f432480c91391038e16a82cf07b1035e0ba849109262e8a057c3bd081901f603e8140815b140c28285070bf217f40ab815b010e2f1c141407d81fe372c03e40a5906a3392051c1750e2e04d203ec0ff014a01f40f880a3015e23d405680e306f2035a071c17503e207bc34e87831745035e07f80a5015e17e40ba8d970e2e028470e80850cd2035c06ec2d3059e0cca056c0a500fa07c405180af08a223d2052c0af014601f40f880ff014a241c0ba8507140613e42fe8a0b081e184c0b78bb506be281442d86c50d2e240416f81a108010296051850300fa07c407f80a50396077447a817506f237742078c3a814b03fc03e81f1014a05d428183791bba270c2a28148814b0a942af83c701ba2f8c64140a380fa07c405280e30146271c03e81f101c62734309816703e2010c2fc8103087636cc36386e1015a042c08f88cb138a063c4db411f830606144018abb0fe5042e16a82d3100a03ee222841e81c70a544e640a381fe0de4052807d03e2271c0f889c30c26059c06582510fc61b2409f86471b8603ea03ec0ff023e192405188ef02ea1ebc3d6899d165a262403e899712fe24a412980e3133e042c1428a5281c7094c0ba87af0f5a2234148835d0bca2e544c740a3825a047c3248129133e059c3d787ad133a03fc2fc844f00fa265c4bf89290c26094c14782b714ce1a0433d835d085e1ac44ca83190272038c0a58157022a1594051413986fa0e347098992825b192408f899d00fa25b4129897e8253192408f899d00fa265c4bf82530525047e0a080af023e13cc6e480fe823f047c0a04127829a2e0208fc0ff06f2047c28185070252049c3d9898d13061ec4478825302ea37745ca856d081e294c0e58d10825303fc1bc85050a0e17f44be88ed0f52261c3d5816d04a605d45ca80a1013e103c50f815b00a223242008990824f047c28380ff008617e4093812d04a60a443408429085a05fc09c8129119504e6529879e825317e4340842d085205fc28384930252294c475412d8f361e74474812982ea2e8a093c50712b2094c14885e514a6261208fc9610a0e047c4c6898304a60a3c529411f8c26059c08e8043052a10ec6d986c70da2192c370867f015a0a9c4bd879b0f3a232c08f818f088a0a844cd89751a020a240ea8e1e823f059c309843b1b661b4433f82a70d8e192c14a88b912f204e406581e1025903fe07f811f03e62122081c43b1382040c33b81e10c9a0a2208fc0ff1161044e1a481f3040e22ca081c295138235e470f40ff819203fc081820712b1040e42f80ff819207c44c540fd81fa21ac103898081fb07cc0f8888e81930504057c5f109f201f415681ef014a16e46d080ff0a0e040c5258db104820a1414c80af11fa274c3e987cf126626f40b3846101062c5c0df8105135e039c31586330cee191413880fd0bbe032c06440af814a040c6d882990be2292c12080ff0a0e368403e81ef008613e40b7861302262c5c05788f3036623da057c4f90a0e04a40df861302de116c2dc82ad0bf217f40938105023e062c2b580ed032a1f043e189d11196111c29d80ae832b039c309816f08b60ab4041862b0c661be432286c5145e381c184885a8317141c2fc84f90bfa269c3db87b5176a232c4d58553043d047e4d487c50f8e047c4e741298c2605bc4dc81b31345044e3be877b11c6232c0938a3f125d040e03e81f310f603fc28380a51b4216e403e81f309f2116c0b786130206044c14c885315d6049c09441139b4207cc42985f1057e0904081861302de116c28385b903e613e4093811302531c74390887310de21b40df8105023f039c06441138be20b0c0a585070a060ab42fc82810b5621cc43681c500e2367404180e7084e041c43c41038a0e36840f981ef008617c427c85fd02061d746d382bf029a0a1411d823d10e6214c43782130312020c0df810503da198c13641038a0617e42f88299057e09fc12b8719047103fe052807d0c92010c43e89e91b620a642f88a4b048236842dc81ef055a17e427c85fd08b605bc30988ff0fb624d43ee87d90fae26fc0938b17037e04144ee89b10ad6039c06489d50712154c0768bd513c903b622d8a43096903262b582ad010618ac33286f90db207b451785830b4616940c5849b082d02be2a98a5c814b02bc03e80a5019236bc14285f11496090428382ad008617e427c811301da35ec3e889d313da1f544de89af08c2182446581bf0b4215ac2f586d70cea1bd41388a610212276c31b89e281db0a8c4f68269050a090428384f90c1223f43e889d30fa61f3c3ea89af02ce) (ReplayFast.packedGroup 6 0x1b0436f86ed09d611d42a540938072275a011c093005e143400283030a22126c5b984130b7e2dac1b88b650612008c52b4093812600bc28680050606000417e830916c22e2452d8413087e0b72049c02f0606000417e830916c2296c1e482dc805f1434002830301262dbc0178bb708262eaa017c093000a0004286830914d22eac16e832307422e5c01786dd0619024e54b850d000a0c0c5b785110002118422d830914d20b741d083bf176e024435d869f01250b3617e8b60800b0c0c0028a8703b22b82011c45d08be116c1f58e35062a28c2002c0010a1a117422d8023065e0c940028a97176e2e5c08e86910c5e1afc1848a6905ba0e84220802f02422eac1e28ac0800b000400283a105ba143403583b306120192035c30914d90016000850d000a0b74035823986122912035c2dd00d604741848a5e80d70b7434886bf061229b416e845d08b6110409080659c4e2922002c45d08b60f441dc80050d4a00bc5498baf17262af408e81210d221afc220400588c21174347806b151e0c3c00280651bea2a02035c6bd0d1e117422d811d173614ec55b40238a1a117422d8bbf00d62a8c11c811d17420c8c5e2802307a20ee45648bb3024214f401740238002008a11cc06b177e000428686910c5e00bc5d983b9004501ae00083a100470b741848a70800b118422e806b09a60c4a000c50d004600042558b0903b22a8a000c0011606079c54f400189320bf4184851105da0e1416d841305b2000457681e7151d000629682cd08ba117c267830d06e21a5434886310b821974317802f07160eb40028001014e194c263823915fa2b6c6c28aaa870b11e41cc838503ce2a2c5228acf152d0dc6267830d0d2613aa176c30905fa0dc4176443f87722e0a176c479073211f416c82ec873329345738af9159e2bd2176c43f05da0c541cc42ed85da287c53483eb14c910fe0f38a8a873310fc5348a6507d60e6221fcaaf087e079c54b443f87d60e160f38a9286e3104c1918a9b03ce2bf2182c3a10a5a00bc35586a10cba1ba42098305176e0f445624305806210fa011c0230a190476230845d0a85024622e845b0aa500be22e845f0a5a0e12011c49908f2117422f8023060a0c0c17b8a6f17762e2c55783eb17620ea429683850c5e1a1416b802f153d008e23c845d08be2ddc17e830916c2295c5b78045155e0fac5b5852d0122018402e819b004600dc5588ae1075a0e14354846e81232ddc17e8b610612295c5b78479155e0fac5b5852d143e011455f846108b60244044811d0a2e12cc351869f06e112ce22e845f07160e1405380ab07423804558443f896611ba08ec52d1482120423f845d08b2117c08e817502ca373c011803715620eb41c28b251b19104e22e845f0a5a0e9421f8413070910fe22e845b0b7e0e9421f45538b7e10fa186c46108ba133c186454d835e205a2a1c069061d14f620984408a770484220450d954e0764586409381260dc225ac61f057d013e02784b48a0727fc0ec81c91881012e025819889d33414684830117dd128662e8c6705f231ca0bdc4a102f6250a25ac4c305e112865f08bdd05f22f7a211c5790801105e3f087c90a8a05021fcc5350a6618121e3c59f086217121decb5516a605921cdc5710ade125a1cbc0e90a190e463118a4a871f05ac6f7422f8c2e05c41174381853a36ba1b5c54f07010c7626d831c869312fc30240b987c602e41ed431989122d22185c479090613da136c0071225034e3108526819b034c00080cc802b0b4400a423f847e2544216894e847f10e4136420f841e08fa116c30b045a348417b8d2485ff10ac30742b78a022402150c57d164507a62618af083a7049c11e40158976125a006c00d002a017a096c1d30259077e415883306fe20820e9c1df03d2305c0e98c3283d3079c0f4428f801e005c02f4289808a151a12fcb3d1682251a123c25f0a99083e12381f7041e265a11fc23f12890a0645588a703fa228213fc93b124207f449e41e983aa07a46554275895e0d841b4894a84e32f4417c8bd283a3314466381d119fd09b621588e48347068c4318aee84c70fe421342518a5a152a123ca0903f225f211fc95303fa249a11cc4a1030d08ce13a840c845b0c2c18182fd1a3902561268094825b315c68181d1199904a60968128843f325c1d48c8a843b28041b4894c825b04b41298744842f27dc12288dc84230bec6344203862a0d520f6c40f07221032094c1290ea9009630988a5004906ce2a284371bc906860fd87bc831b01740dc40c3818619aa020c0410319065621e88d0831f1824367418b806e02dc06d4185837a08cc0dc417f82e611c20a4c61514f904fe2278560827317e42fe890e80530414014412d8e8a091c3a04129900e09143f7411f86f20cd208bc36906c2234a085c1171221040e044835481ff03fc081830905fa3002081cc0905fe355a07fcc051ace0c046a740e3829a298a06bc5fd0806178416a838881ab1ef40a082530e7d01f630185f90c0217c403e40c98c0618044cd89711b25012602482f0815f137c0e240ad959a07240ed8d191a1e0c045fa40a380de059203ec4bd0331011e023807d116207d44624047815e011c2798968808f17c407f807d0146222c52580ad015e098c02181790a060de46ee8505008e2dd420481490b1222fc45740af81fe)))) (q (q (q (ReplayFast.packedGroup 6 0x37142d8814702ba12a4198403b800214240ae8304802b0054002845b08be288422e845b08be28c418a845d08b6117c518800106ba03ec1dd83c30609005622f845b000a288422e84451461001616d800502c2022400a803b0002117422c845b06ba20c44178899147215cc1b68a370a0e0fe4302851f0952136424b82e901220c941a9403b88ba116c00a8005011222641d0800106ba0db451b8507007612a428f403b82c21164000845d08b6022444c836d146e141c1fc857f0e1e156a010c5f707ee032a00ac015000a055c3a5816108b200041fc83a10042156c207830c804300541ae831506a60ba4168800502ae1d2c0b0845900020fe40ad83a10bce050c09e85e308b615cc6cf86050b62057401083ff08360cca010c3a105d20b440ae83150a820fac07d844d01de125c2548334802b00140ad83a1000217f4285850906a2100c16a853702ba0242002c06b06ba062c002806b04060fac000835d002a0d3407d844b1b69005603585f9000a0e8410183eb069a109c08a81190296022c1ae80fb1602141c28482eb05a2047400085410bce050c09e85e308b6112c0778021002a26940ae803b00ca02cc18488dd14222922077c83f0e9e1dc413187fa802b00042c8845b06ba03bc19a84a91b4e005429c80b31b22085c504420386ba080a0cac43d0329098e21e828d032b272c0ca415d895a36040078496823b142c17483588123024418182cc81df2d5c1818b4a80cb000429b85390a560192059c0010a6e14e429580650a220c0c18480ef023a02cc59c411d8a6e11f41d089a51b020cbc532803b14da0e9c52440b388ba117c5b28b6b150e02cc1c586dd023903be5bc89a514e1019622e845f173e2d1c5d880b307161a94347811d153d0016000845d08be0d74131806501de14ac29c8537000a0d345cb8bab168602cc1c586a50d1e047454b40ef8bfa14241d0800101de0c142568d81001e0052032c3a1000211641ae835706b20574174830505a612b46c0800f00c9098e1ae8263031505761fc85370a6605741ff4263861e00041ae82f30a6e17f44d085090a16098c24b430f80020c36256830596de0c0c5dd42f38bfa00141ff834d037d098e2fc835d05e6055418a826306a90bce00785070c0617f41d0845b06ba10041ff834d1b0220e41b6873105e6135420e833285e7124c1d0800102961d2c2b142ed890a1224174823987120d4c1ac831b02b6108c24b41bf82aa056c1c1842683170c541ab40cb82ae0d3c213400587fa0fec0ad85fd06b1000600080051775019618b84968003117422d800113c500be1a983550bfa008e0ad840280030234011800108be116c065806505aa062c0178a33107e06fa017c08d00460d74017844b023500be032802f074229ea0c5c45f08b60d741ab835302ae0fac3a58a3280cb032c04680230002116c1ae823902720b4403283570316055c41f82538b52109a032c0230bf2109c580835d011a032c07d802f000a0004286845b04a60db422580651139094e011808d0a0e032c1ae80fb08b6112c51d423986ba03ec22f845b089628ca065c45f08b6278401182ed06ba0004046845b02720b4406587d10315032e000802f011a14341ae80050046094c21482ed011604e416883f10bf22c04065842706da08e4032c14b074236b402882dd00ca2dda065c5070bf204f422d883913fa246c1c480cb11b908e62fc813d08b61cc442a888907122134065c53f019608e2176c35d0002008c046845b05aa0b6c1f5839506a6040c28383890e620db441c42db88be116c4f0425388be116c07d811b07d6278208dc35306aa17e443f40fb883e10842fc8dbe811b118422d89d28117046c6e0402f8046118422f845b011a00bc0458a13141e286c1c684471631022e22f845b011600bc04680230002116c129840501f5094e1ae881d103e28b40c585a907120e54109c44b083d03ee1ae8001004600bc046845b081e2ccc07d835706a6055c16884210316111c41f40fb805e2ccc20780230bf203ea017c023000a118422e845f08b60d745188a151446101446c8a39005e011c1ab408d88ba116c04689e2805f116c22e8461142a053c044889906da014c51b802f0482094c3c08a06811b118422d89d306ba0004011808d08b6084c1ab835302ae0b441f5818b084209be222881c8427008c04685f904260e3407d42138a0e17e42fe835d0002008c04685e70bc6116c40e881f14520e241b68395112e107c58084270a7e10a4486814b0236084c4fc826f051a19cc6d686ff05ba172c16cc4e5066906fe1ca8388811b117c22d808b9442117c22d835d00461184509899108ba28c4002800105b20d5c1a9808b011a0bcc24184451ae627ec0e381bf16690b6622f845b104e1184509845d146220a42fc8389072603ea11cc21313dd062e1a9835707d60ba40ab8147084d04e609c8352828f16b42d8849681232e2c17b8b7680d7117422d89e280cb0ed41d48abd03162992011c45b004611744f1402f8bd204f40a385e31b0d008e230845b062a274a002c02306062a1c01180050606079c5704023804600bc002800107920b7411c830903ce2932011c02f00460014286849b00ca01ac1dc8baf060a2bf2035c02300ca000416e806a80cb0c24000850d01220e841d982dd00c90246286849b000a14442df80910d7e) (ReplayFast.packedGroup 6 0x4b614a801d091a0714096847f091a360c27b41d1892211fc2ae82cf05aa0f7c1ec813303a10a5600e848d050a0a443de81c505160a543dd87671bf217b46bd42ed86ba0d7c08b881285bf14045da42cd88920442106c2d105aa15a42b5820c857b117c22e8824831f0b44169818e847f0b4c16a823e84030b4416a87e50cd6202a0a2c2d105aa080203cc14500f205e46cd82bd00a21c0a0eac56b03a90b1626587ec856f0b4416a87970cd61e920cec2d105aa15a42b5819c8543209433587e8851f13f43d5428783fe1e92140c82b1b5e1cb213fc4fd102109ee156879484eb0cb40e7426f8392076461d413f892211fc09f855c84bf1edc33587ca81bf037c12f4267894e2c4a046c2cf05a20b5404682f91ad60ea46b840e1998e007c167801105aa0e846de82cd01c204cc677426585a20b3c19e41198aea0462020c4b90081097e16782d51292351c64d83ab1ad907563f8866b105904ae1ae811706be1f0a014c7e1050a059c23586c70c960b4c16a802901161f3409581e10df900a63dd860d050a059c23586c70dc21b1433980291c3e07544634139828e007416784550271008e011835a84a70b4c16a825284a30dcc08bc2d105a6045a0c7c375020505a60b4818f0d8e1b8421d860d059e0b4c19a84e51bd906560b387e1082e06543e4424b88aa0ce211fc74d01161d0a109c2130e4504be3f087cd0c16139c14a812e8427082c3ee420d8fd619ac41442018e4a19ac39641f98c2611a20fbc1f7107a185c42141f78c22184c41d41bf82ee0a7469e41a58f1610bc3c6419d8ed219ac3b6414b85a60b5458c414785a60b542d48212823b047410681f70e35047638c81fb0ef1045e28383528223044421240b98fce19ac40a40a584b215d411d814d058900ee4678cc680730a1c0d9400d80c201146ff814712520034291837705e2120c0e281ce801b06946ff8df503d202940a38929033a011c08b804500be00e401b828f001a0b44044821706ee206c26d81270a4e05d401d80b9029607e205cc24b04ca221201dc61d08f2121408e840d1afa0c9c1cf80b9007608fc10089491add06966ff8df503d202940a38e3504ce0a841258884828f029402382af02f206fc0a384bf034906fe0bc82af014a37fc0e781bf18ea07140e0840d07e6120c50f84d504ee1b8c50b41f992ee125a0f7c4bf0afa2aba0a3c1791c8a07bc0a38479034907be0bc8483034b2cb450f4147828e069427b41478c3e051c6d84117808a37fc05281e9022e02c40fc82f1090607140f7420f8ba20c2a0f7c1ef03b207344cc84cd196907e60448375014205e443b4117814a011c08b8877034b0de44d9411792a607d449340a5833a029412081a4814b067408b80a506ba07a402882df0722094471a82a1050209fc073820f02de07e2128c3750149093e30d85970b32155c203421d86ea38d20d2c1d3022e029404c80450696391449482af0c460b0c30281a5039e17441858375143d06966ff81d3022e029404b8099008a0d2c1ae8e4500a2181427081a5038e0b0c13d828102ca039412f820e83a712fc2b98aae834b138413c81c6833b07a405881d9039a07841318dff1bea327c0d28cb4822f0de405240b18162067412740b1985a06b460840a5860a029404482cb1251029602280a503d2014416f826f022e181c2c9862303a6083c10e80b1050209fc0b780e708e2097c36282450d2e248c15b8940822f014408b892883f3097c12289351246250423b869b056d045e0bc8a4b058a090412880b109a207e428a85170a1e045c372896084a309d4499893511462cdc49540a59c8a011418280a5055e188c0bc805f1bfe0b0c01c8717024e13541378e3505e2151c2ca825108f2121430285cf0ac637cc17643058c42149c144c507051102960f4820f014a0da42c48934843b083c1af821d06d226240fb84ae85eb135c26c860485e7039c1268e0685db0f0409c42eb88ae0cca174ccc703b2314216dc47b09150b3666a8ceb075631fa137c4bf0ae60bd2131c263034a06b4653426399ee067467e42518ae60ffa002c6210009093e0d28c26847303a43568396842f0224283837706ad080e0b8885a837f0a140eb8a16831715f431d415d8c820332097c435025d030e0618d90829715dc133823c828f174430241438c3e05e414c82c28147070403680a2827b1a9c0b2413986660c7419d408d811a34ba08cc62104b6166208ac16302a6119c07dc0a10b79032e0658afe81df0c1c48940cb83b22a72059c4a508e60942048c6010be614841958526811b35641d48d5280d7189429040658862093a010c6b70d5d00562ac8551092d0016465852680030234010830f06ba00140358015000237842e984450ac500ee310861d0ab50086035800500020d742c78de10ba636d200ac06b000214dc00285f10bda0d7418a835301960d5a002c00108b60d7400280150076008429a85370a660244017806b037e032c1ff83570796141c514851700c9024622e845b062a278a010c005000200ec01083cb08b6276a010c30f06ba005404880b30076001422c845b04de0082059c2d505a60b4409c402187120bb411c8147092e0c6c1ab816100421812048c03b000a000422e845b14460f541e58304807701ac00a80050002116c1ae831501f6046c16a8537071a0ba41f5881d0076)) (q (ReplayFast.packedGroup 6 0x352a04ec49108fe008c2ad801f00220b4c16a8d5f0756036c6494079859e0b4c16a8d371aba0ea46b14065841207d410587bd0e36050c3cc402181da1d9c3ea802100461f240888141020a18242d0849108fe008c04e855b04d2007c00e848d059e0b4c2a2843702d2089c0e38d1b1a2e09ac2e4870706661b344b94039849a224a010c4290282041430485a10552008c01080b9103e116c0bf880902721e8a010c429089a00840b48141020a18242d082a905a20b542a287d508b600e43de817700ca159c2b580d708061e5c08480e5025605bc3848db3050a1b2436289eb0c8e18cc3f6807b00f204fa032c44d085204a403287a70a0213f44068251106504a622d85450c12168415482cf05a61b6436a86cd0dfe11a42e2835d05b1019601c87bd0a8a10a430485a105a20b4c16a84f900ca04a4017835b06ba056c23484030d921b1c2f786f50dc229842e48241050a0b02094c12904fe1e82032c10900721ef40bb84290b420944032828513d5019631285450c1206cc2e481710e0a1c1c37a86cd0cf22984234841904820d045258728807316840b98038804305a408281410276051c414820d10621fac0a4802100c9051e09d81470f9504ee15e8141020a18242d082a9004604ea0b4c141020a18242d082a900460b4416a866b057a05a409dc0b9103e206440a810902fe202409d86d90a021e8a09dc6cd0d6619e46d98469083204ec19f83e882ff063c12887a30e56208411784fd0ded05a616882d50cd60af40a081050c121684248847f004602742ad82a905a615140b48829041a20c4032837f0cf2357c6aa86d9068a0a3c4078251107505a608281410a8a0b4416a866b045218242d08147104a042414585c90dfe19cc49b82b6828f050417f87cc823f184c12a846881db03b4082c09d0fc103b61468141013a18242d081050046065439f409d828e027205cc14100460b4416a80b8813b027407682cf05a613cc0b4811f0e5d05a60f987a681db02743ea80ed029b008c3e440ed89e60b3c169824b0856050430982510b4e117415480ed033a1dac3af81398a021b54362835f08d103b60a082ff04a21e540a08613055204e4100850102d203b209cc613055215ac07685010f8502760a0802305a20b4c16a81f7013a208441d883305fe20ac09c84f90f5e1404408835b02b6103c1fe413985a20b5417f882b0cd61fb42b585a708b610ac15482d301da1b543ba86c508d20d740178138813b1f3404e87d482930dfc1f3409d83ee027409f818f029213ec27e87a08293008c0a487c8817315a42b580b8829307dc04e813f02920d942d3845d0552050421584690d8a05a436a4149831e169c22e82a90282008c40482ff085608042b586d501da1b143b5846906ba04e209fc5a708ba0aa40a0802305a20b4c16a872b05fe10ac39681450ad604fc36a86c503f20d741b2802f0e5104fe27e871a813b04242d3845d05520504011817106de08bc362813f0ad202740a4413f827e05020a4c6d509fa1e8a09fc45d050e08bc36886c502e20b4416a813f02921b542b3840301ca194403d82b6829313f415b413f845e1b142b586d509fa1e52094c4fb0a021eba06bc2d105aa15a42b582a0804b0cfc01240d58046103a047c60d052227d437d8dec804b0b3c1688c9107523212011c141011e008c16782d3089e13cc19c402385a20b54012866b0faa023c1698023005e040c30980d501ae2a84234874d085e04e439a40d78c26116c06a82cf05a20b4c16a86c90d8a191c27f805101ae1d343a0812b0ea21d1c15584cb09f635946ad84150da9035e06a82d305aa0bcc3f482c51aca356c208844f1ad1008e16882d5004a19ac3ea8613011e007c167801106ba09d409487bd0c3e05241bd80d7029a05fc36486f5027e15041f080230bba0a7406c402385a20b4c16a85f70bf2008a0bfcaa104061c520a6c61f0482369a06bc49508fe0b44169814d029e035c1ad4149825209d40bf412984ea0d7416882d5004a19ac3ea82b5025205220bfc08f0922007c167801105a60b543de861f02f20b0c6d080d907c236dc19c414985a20b543358613059e05fc36486f5027e15041f080c702921d042c38750829305cc16882d50cd6184c53a80e501ce100c1628567029104fe2c185850ad60b12012c0250f95040e1af836910210356223814a804b0094008801f01b20f9420682cf05aa24fc09f83da804b023c39f80d5004a0d743ea81030e460dbc12f87dc82070d7416882d3020604e2012c08f08a61f5407482cf05aa184c0b7802514ea150428c40d5848206fc06a4275889e023a12fc2cf05a613cc227833083ab0b4416a856903a9023e04787e084ab0bb41b4884483a30b4c16a85a10b3e1eec04587cc82d30b4416a85690ad6097a047c08f0f7a03540a0873f02da0a9c33e86cd0faa27d421682930f9a0b343b3412b892211fc246848705a20b542b4856b096219ac3a0408f82820b3c248847f0aba0b54008801f011e03641f08295088a007424681c50ece1f343ea827502d100a63ea8767025600a2096c2550281023e0478177003a12340e2847f1b4e189427b81ce811f0a5400e848d038a074409682bb039e124423f855d091a0b3414b85b702ee0abc00c801d059e0b4c16a84f708a209441f083330262146c1bc840d011e11940b283f50c09) (ReplayFast.packedGroup 6 0x305c0e68caa803f07240ec8c32803b097403040198a3614741fc40118bfa17c42ca40018002004439181ff0f290006000819b18f60092000c00100521ef470a877c80230b3c168801900a205ec008803906ba007c3ea81d714cd0066008803906ba1cfc00e801f0f6e039c5a087d48023004400e80010032121c3de8199004500e60008011003e0b3c168822d04ba1ef4014c1f10f29008e12e81b680430de406940118032004402f801d0042006401140258032004402f81a28047121c0cb81a28043008400e878f0efe008c38c802506ba0d8c08b8784804b007c39b80e7071e05ac32386c90f1a007c42c8b4108d61e443de84291b42052c0d2875a80471de4008801900be099439b80e705a21b9c3c280830a021184155801f00021e34703816f06be215c42c86450c8e2d043c487910c661b243de840507020404235878704a6008a010c02100a20b3c16884ff06f200e200ec001003a096c012802880731d4402b878e804b1df41688051059e06ac0bd4021804a008439b40298002007412d8011059e006402f82d102f609643de82d50cd61f743be87cb005206b443487c280530b4c10b811c804b015c01c402180aa1c5200ec01f003a12340e28884803f1cfc014802104820004248801f090e0894012857500ba1ef470a80f080bb009416882d50cd600a40b687d50c321e540fe8064804b00a4000805d1c2a0092032c2d10fba1f543e587950dce0b7c3e14025804a1ef202ec77d04921eda01cc0530e3100a63ca802900420004248801f044a1c8c05281a0805f0c1c68640298e461e5401087b70032121c0cc801f0922089c008805d00a6007424681c700520b3c16881eb17d22f9c17c8bea80532fb41158be48043008412287b7004200a4391818f0f860b4416a866b0f9605b43ca87d50c320b7a014c02103f61e52012c2450f6d008612080010f7a188c15f82410f7a000431180250ece0b54169808b0f7a090401080010c46009401482d505a6022c168866b00021ef401086230fc21f343ca87cb01d2369c13d81790faa1c8c306807b020d00a63b387b7005e1f843e68179086a00a4109402f82ce090400082490efa38543c087230fba01d40974025852e0b02010c0210f79008e011842b08721dba011c773086620c2010c2990969000601280d5000213cc0108023059e0b4425088cf00ca07640708820804b008c4b440018faa0b4416a807900421eec0a08001029a1f8421b81f90d9a184c0178461004a0aac2b58039011a074436c408d8a021cea012c2d505a6022c3f4849108fe008c2ad80d70282184c3f0814d000210dc0fc86c70dc20f1c2cf85c9081e009203cc66b029a124423f80230ab6007c008840901bd00be0a6814100f21514017881280f30534248847f0046156c16780d5011a351a017c7b3031e094439981ff108900960f28cf4800300840a08023059e0b4c16a835d0002009405c87f71046022c30488190b3e207c03c8809005e0baa03cc17f055a1e8a017c2d505a6022c40c842d06ba0b3c1b383650e56208419a84e5011e1ef414b8dae804b124423f80230ab600940178079012a0bdc1d58023003e004416880db1921025601282d100f2124423f80230ab60b5417b8d5480f300bc0128023003e004416882d507520ed417b80db191d00be04a8023082e01e41ae849108fe008c2ad814105a20b4c16a809d1ada355419f840907ca00bc072409d889a009403c849108fe008c2ad8141075603b406e837f013903b6214835d059e0b44169833f171e324409983351a521394076883710620d9c1b2872f106636bc14887bc81db0d04000841506fe03b40ea88410c261bdc08f40ed80020b4416a8609078e1c1c37f86cd0daa15ac106836706ca27d40a287bd1b5e0a0433587ec804b009404a844d0046105c248847f0046156c16782d51a860b4c1ae82d11a6a03741bf8141013b027412880e59026080440780390e8d0276011809d0206203a04ec35d05a20b4c16a818f005e1cb404e882881bb0d7401182d105a60b54406818f04a200bc418872f013b0dbc0ef409586ba0372012c07906ba124423f80230ab6050416782d105a60b540128095013a03942a28777021a10cc6a08d3106fe0cfc416802f1025039616782d51a92350c208876f087a043204ec49108fe008c2ad802102820b3c40087f90a8a10c46a44095892211fc011855b0042050416782d105a60b54045811b10021fd42a28d34804b01e4248847f0046156c0a082cf05a20b540128d431a5a151419f8813031e0944399836d108900961ae849108fe008c2ad8021059e0b4416982d5004a34d422b808b0fea1ff40c782510e4e0dbc3ff402580f20d74248847f0046156c0108141003e004416882d305aa15141d68801011620dc1bf882d005e204c06d802480f3124423f80230ab60b3c1698079082e34e203cc49108fe008c2ad82d305aa027406b8d5f074601e4226849108fe008c2ad82d301ae0b546af83a307560b446a68ba51ac20d74167833509ca00041ae814100460b4416982d5081219ac01780950c1203b4106883101ca203a076c1410c1203b43a087e902de0f1c37d846c81db05043048001004215ac01c8747047e03961a18701078d00e62b58038812b21043ab87f10c2605bc04a40d78046105a04ec2d105a60b5404e83a905ee))) (q (q (ReplayFast.packedGroup 6 0x13600183f88097000c0254041800637ea01fc003017d00d600184bc8067000c2d9402d800614a2014c0030c09009e0018164801305d4046400780060134178400381ba119420380071226119c23280091c6a0be424e8027005a00cc06e80510006032c1d083cb076e03c45c88b850d061a24342852d01561a8432186db121203b40148d8d00ee1522013c03f01b9001e00180cb000e0cbc00380350c0217cc2928007004e00d408a4027800e009c01a8ba8804f001c001805d0195001e0048b711c8a2d8c020800716fa035400180cb08ca119c20684070afe0e841e683b715662db405589130936152437486a115120e1c033802b05c20b8c3df8626800f009c2328007080e2dc2033c06900ce040a013c0030196009c004405d87920202004c05d0122029c571891300122ba41808a4e814f05f402ec0a901de017201fc003007e032a02ec091015202ec02e800301960cb45b480a7122502ee00180cb01762a24004832912262a3417e8a908177079c5bd800912260c045c640a983b2291a053c30914b1024653580030196244c074830717520ca45b8407782ce08e202ec003065e032a020c2c705922d8a004c0030196119423382e5079211e4004403580060ca4065402787aa3892003c00301960f2c1ea8b708007000c06f807707ae09b448980070742009c56c8b4d093e03ea013c07704da000c06f83d31226069c0834003800600d408585ff000e17cc2cb80271226037c1d080d7025a05042c080bb161e0ee45288b7c806b000c016802701f2244c06f83a104da069c01a83cf07760104722805d15c62db424f80ab068e0484544405d9226037c1d0849d14a2033a020c91301be0e8452c8a4f093a294201ac027122609b40d3802d0006001c06f83a108ca119c06c803516e202a4078822b0d06197c0208e35170d00d6001800701b217fc0af826d031208f44898e471c8a2e1c07580070be617fc2cc802d0006009c214815302b2118c18f81351532036c0908917049a2412013c007004e2d34489830714aa0be40634027800e037c2f984650bfe04340734003804e09b44898003033e037c01a802d07ae0f4c0724035800e17fc0af802704da062411e89130006067c24f80df0742205c6dd865b014e19040d881e30a720422013c913000600d40d780270bfe001c2f98597093e037c1d08a5116562df201ac0271226000c24f800701be0e845a68b5b006a02f4344865d035a2c7a013c003000e009c722805d169e2a0c0808b510656079c5ac405d822200b406f89130006127c1d081af00ba196c32080cd02420244554411181be17fc00385f30b2e244c1e880bb0281009e2ff80070be6165c013891314aa2cac539410d879e18d2080c2fd1225000e08680271226001c06f83a1149e2b645718111161e040453c8003024224240ae86ec8223269457d410d9226009c5278e45019f0be457440c79c8a2d3a054c0df08520f6c5de8b44804f009c01680a908ca10340138913005a031c06b80a9000e037c1d084630176236c46f8afb178610b41238136818f244c06f826d07a606a408340a9800e037c2f985ff1652165a013c00701be17cc2ff80c7021a044401385f50b2d009e063810d02222ef40a9815f000e009c48980df0742058c2328159081a2d141de80a9019e0c1c3208b710dda391c5e1852f1211044606f810b01de2db41e78bac821b014400380c7122611942ff837d021609b40d4810d0822044408b824f0cc1045e4898465081a23041808b868223037c0778b67079e036a086c00704da062423181bb1151042e00380df085217cc23285ff0b2e10341ee403d8d161a8401e41098886029c11181e2820f2bec06f83d701cb037c1d080e516e1039e003815902c6057c0a983bc81b3058c0af815302b2039a03fc03701b1001e003807f15f5001e489807701be001c1e780e917520cac5e081e7153103a618482fd01d101fe03f8076800f01dc003819f08ca041c2c8840c820f127c06f83a114a22dc2074c0e914d50416208891882072d9c71d8b30820314b4297810315ed024606f80c70062061c32c86db01220ee454c409181be0e84214846507ba38ac54a407781be10a4080809100ee2b8c53c8003018e1ae41f08103977a2b5a03bc1d900ed03ee0cf8a5081230244489842902a6056408180030242031c09a81d902c6054c2338105065603ec5794105885217ec2f985db1616144c2df891c820710a42fd81630be611940a9846702060cac1bd85db154a026c28985bf1c8a28d450e82e11519040e0b1815308ce03ec5484101961e076455440f1893a00cc16b40ed894600cc34340e99c8a2e1a073c3bd14d603e456140e58cae099a070c1f312f1037e04080dd9532076457d40db973210445d640d78936127c58740d58a5a14bc5b68bbd1675032627684f100f100a605583ab070d003e0078028817312a45dc404d809a14c2038c07109c60712052c5fd0be2165a002c4bb069100060008004802b000400a409d80020e6a04ac0010215023e0008dd6811b00045ca408b8002171a044c0011c31020e00088ca80f700042b240798002125a03ac965113d019603281c91871019665881cd183d017e0ec81db18c5017624f854c80af15bc1b5405589be032201cc6d30b75005e0448356801f005c0c0800f031900a63468792804b) (ReplayFast.packedGroup 6 0x24c004840e8093380c2074039810a01246fa803880a7103403b840e809b013410381f110c901360708870805f12a416d84f6802713d427780a6800f01346f84005891e120427b40038006001400386210a42073c00180050a4602bc06380130695001e0038003000a011c03586cb037a0904015852306ba007c1428a6700c621c40298112801703dc1f7808a800b00140038204800b000c00284f100160cac03a802f037501d600282570006002c19580be80bf02f40e481d91869012e13c81c280171894293804b008d001600184f300be12ac00f82a5053e043c0de81b9000613b4192832b121601d40c2825b046208d41418df5000a002c0278d81046603fa03ac05f065606f40dc8003162a02cc6fa801300fa034c130405f837202fc0c8801f053e001c007800309e213b401780c900f213fc02f808080df02440e481d91879017e0278071000900be001851b0a3a06241218007001e007c2768373009e00bc6fa81c3002609e401a8029014e0662015c70b040e1552003c89500072834001885d01aa000c506885d003e001c14b81b9162a2c4405940078006217450680d50006283400f800710ba0a6401581b91622073a015c00310ba06f400f8a0d0572000c007885d000e187c2eb84f509de00ac03a80470ba20abc0dc8189162a0334037815706ba0d642de402b84ba00aa003c00310ba283406a8006809709740de4007800621740de8003003e0a8c42e8a0d05720aec0038a0d055e007c0dc81cf04ee09e40664007803e0a8c185801f141a0ae442e82af03722c5402582770165000e50682af003e05e404f80e3144a026c1ba808500060a5c6d0805d000e0cac0e74003941a05e404d8087013e0dd407182af003e000c04f83750196007c15180d1141a05e404d8085010e2894003832b039e031c056827303160bba003ca0d055e017c6fa830b000e00ba068c0d51419032e50681790136021c00f80cb03260342001c61f053201740e780b30ba2000a065c1790136021c51282af037206f40cc80cb0576073c1078034815b2c1c0f480ac81af292c2f7861f163608ec15182190111035612b81bc80df035403781f3132e25bc25b88b481ab082c0fa8867108e12dc43040d18346033e1738934817f06e458a817b03b202fa066c0350095032e714814f12e2120c02540b3816607640e6809101760c045ec4081853e086c04040b18162078413140bf817e09c41838210818f224403180c706022b540ed8c1a818f07640f08a18818b103404940bf98b631841808bce817b0e7465640bb9836073465740b3964207240488b05179101e626c85af00f101de1f683e080cf0ec403b81d90166019c63240b387560ed4638400380060bc2053c57b0aee01e2052c6ef0675017e4488063060e017c5938712813b15cc014403980ca00e40e481d9187a0c0c61a403980720242049c4a103b233c466a82f919bd00be0bd81c9005d024665a81cd184d01ee1378c23039a32ca033c3b318bd00fe013840b00ce03dc01f83e080e70fd4206406f910e213c25b889a80db25ac0f988828077055404a805c806301ec0448072805f13a4018802f17e100c617c82fb17e500ae04e8596804b18742908043008e020c2a780a4803f007c50b8031003e024c012809f065600ac0ee8bc9060e3062015c025014e027a012c01f005607740128df500760cac60c892d00da01bc04c802705f202cc60d403b803e0094038802b03ba307426e81c31bea01b400580a1183e05d40488303183200ec2558d81065e269427983b907a230942da8c2b1842302c09185c30209024600f81dd183e145c0128df500da02840ba8071183a002c1818c19007612ac6c0832f024a0ee41e88c25192a30846058123012100ae00f80251bea00ac1958cbd125a01b40378099004e0be465f80b380760fcc10e402b803e00940388cc1182e37d40058cc3060632f401d84ab1b020cbc1dc83d107423324662802b18f102462088914804b00940e581dd182500c6018801f0126024405381dd17920c1c1958c18814f007c5ed83070175024600f8091003e305c0e680ab195500c600f80930062029c0ee8c1f06122f22053ccc306122f6a049cccb03ba309a018c01f006202460e581dd0156304a018c01f19860c0c17e8cbd012632fa00fc09103ae07640188c5503ae07640ed8c57003e37d41958c4700de01b40098a8505f20c1c6248bcd014e026401383f306ea0bba048c1d703b200c40ed8c57003e37d41958c4718aa0c1c05e403183ae076462a801f00e2312c62680bf013e00c410b809f035a075c0ec8c4d03b6315c18182fd188e312405384ab05ba0cbc71a89a507d60f446298c59189e303429682150d520242018c1ad03b6075c0ec8c57003e0c0c62380a709560b744d2812507420ee41e88c590b72313c6068031016502fe0eb801f03b6076462b8df5061202f66c78bcc81770cac65e40ab9b1e37d2054c0350331029e46782e880030de42788000814705440b080a08123129440b403d807a0d84262403d93aa0da44e9402b81560484015803d0c7a0342046c0a10e2e031404440818c7e09f201bc51d024d00b601b802c80ef01dc0408c99075e321a040c3a3074a323203bc21f19390016283837312e20d5a001c00300090066001801880d3000c17a4067800604f202ec0030145)) (q (ReplayFast.packedGroup 5 0x15c27981cf1c42060c02180828023001400180590002007c08c8e15054a05d440d8013039e38840c185fd008614140088055015e020c00d853701e603da009c005003e3854001805900020a940ba829f056204643108017000e004c6fa801b010a0284020851b013a03da000c0051b92001427980008017002c0e481cd14ed002e56981d914fd0006000858d0b22096c70a80050c42000c02c801f053e0a940ba802100660ac40c18013038a09cc4b8802900360104021800a804300140018007002f0a24010400780de073c018801705fa0cac0324001800a18840018059003e38bc0db802d0002175c0124001800a38bc00180590c4206dc016858b1c2a007c14f82a5012a00cc0ba80010312090c0098971019a00d402080f5002a101a000c1cf1b720002002cadf000e0012016c4c10b2e15d40cc40079c2a2832002cadf000a24940038005141a05e415781cf1796007c01682731b2200bc5654007800a001c63a402f944e2242003c0050006007c4b481cf0026060c02d8047081a001c1578179057600ec01483f5004e017404b8273052e00bc1e880a4800f00140018969039e060c1308007056603d404c80970076009a017c179024e0b2c04681ed011100b60e781b7162203d402e401389c2012a003c1cf00e20cd419b83c918e9001656f80470006007c02c80051c5e001c2ea85d100260cac25580a309de00a405380a9036d004e002801f000e17542e8800300b206dc0c482430025005e037805f05f200c2009c0470052000c0db8035033208dc6c881ef0189001e01e802f0616000c02c8005036e066450681790312090c717805b003e001c1968375143e024c207840d00260a5c0614013812e0a8c016809500ea0f8a003c01f024e0b2c03180d6800b011c0cd801f000a004c14c89f3000e0cac1928016800f007c2eb829913e6140c037849b0baa011c15785d11b4205e42ec800300be00e404b802d00f60be4003403980de0c0c0324013803e00142e885d5008e098415980290afa004c206818300f500c605d81c903b230da003c40d081e014c1d083e1005229441f58ae4800b000c02d801f0616001403b82af02f200f4003808f052e27cc0318097065a0c840138135016a00c2003c00300b201dc02382af003e0aec003803d04ae00141518095007100f6023832b09560c940928017802e00f4032403982f20abc18580030072025c1968375004e00b450f8093009200fa01cc179055e0c2c09380a109aa00e203bc0050616000c02d801f04c20a940478077065612ac0048d8080ef000c59f8a1f02ea0acc0498063012e01d620680f5004d018e0018b3f143e) (q (ReplayFast.packedGroup 4 0x2430e80010006003c290800b039d003e00284f30013002463a80090002000c055807a8013000400280030012148c1ae81cf001638840358001005603f40018051003e0a146c78113081a07140e082210182120c139800f036a062c036400f836e36446f3400b9b1e02ba004c00100060024055800300ca01bc0038303008a18b402f400980020014001801f0656002c0558007008a37ac00480110a3a003c00e802303a6165c26180690032005405c40098006000419580ab000e01146f5800500120046278832d06e6287c71a848507d6378c20740098006000419580ab000e01146f58005065a0dcc0278e35036e10141f5859100ce0132000c0050002011c004861d099100260028dc9000a007c00480110025002600280130a3a05d405080851bea01ec00080470006001400f80090c3a148429385d70bb21744195801b002e002e496800a802f149c290832b012e00a400b8053016e01fa00dc0470c3a149c0018097003e14842e885d90bae0a6c4f9800b0052005c0988052801300140048dc8802f149c014809900e6009a004c001008e001400f80090622004631282a480130004002801302ea206c2f785ed0a3a00dc207840d014218e4042831d00120c640084013800a000402383108023103c1198ab50665000600080050022) (ReplayFast.packedGroup 1 0x1800100c2001400080031bfe073c0e284831b1602c40678dc9000b0004001800d1bfe37d40034001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18551 : (runProg 6 (evenMask 217) (s18551,get4 s18551 0) p18551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18551 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5729,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2240,(R Z6851 u44 44),Z2240,Z2240⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z4825 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1497,(R Z6043 u70 70),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z7049 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620⟩,⟨⟨Z618,(R (R Z5113 u26 26) u90 90),Z618,Z618⟩,⟨(R u36 Z1828 36),(R (R Z6222 u82 82) u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2826 63),Z7440,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5462 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2095,Z6576,Z2095,Z2095⟩,Z3086,Z4210⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4664,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1283 u90 90),(R Z5839 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,(R (R Z6911 u70 70) u82 82),Z2343,Z2343⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4922 u76 76) u87 87),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1550 u86 86),(R (R Z6092 u70 70) u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2548 49),(R Z7181 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3697⟩,⟨⟨Z689,(R Z5209 u87 87),Z689,Z689⟩,⟨(R u102 Z1953 102),Z6270,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7649 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R Z3995 u26 26) u90 90)⟩,⟨⟨(R u24 Z975 24),(R Z5508 u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2136,Z6623,Z2136,Z2136⟩,(R u63 Z3128 63),(R Z4340 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4720 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z5915,Z1394,Z1394⟩,⟨(R Z2370 u38 38),(R Z6945 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3418⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1655,(R Z6151 u44 44),Z1655,Z1655⟩,⟨(R u113 Z2635 113),(R Z7240 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3747⟩,⟨⟨(R u15 Z732 15),Z5260,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1980,Z6428,Z1980,Z1980⟩,⟨Z2965,Z7755,Z2965,Z2965⟩,(R Z4072 u76 76)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R Z5530 u26 26) u90 90),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2168,(R Z6684 u44 44),Z2168,Z2168⟩,Z3195,(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4800 u87 87),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6000,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6998 u70 70) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨(R Z510 u90 90),(R Z5058 u87 87),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u36 Z1770 36),(R Z6195 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5427 u26 26) u87 87) u90 90) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z2036 36),Z6535,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3015 u90 90),(R Z7811 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4133 u26 26) u90 90)⟩,⟨⟨(R u24 (R u22 Z1092 22) 24),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2187,(R (R Z6761 u82 82) u116 116),Z2187,Z2187⟩,(R u63 Z3233 63),(R (R Z4420 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5747 u112 112),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6875 u44 44) u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z335 79),(R Z4845 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1508 22),(R Z6064 u70 70),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2533 113),(R Z7132 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),Z5167,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1837 36),(R Z6227 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2846 127),(R Z7450 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩,⟨⟨Z917,(R Z5485 u87 87),Z917,Z917⟩,⟨Z2108,Z6587,Z2108,Z2108⟩,(R Z3097 u44 44),Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4680 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R Z5847 u112 112),Z1341,Z1341⟩,⟨Z2348,(R (R Z6915 u70 70) u82 82),Z2348,Z2348⟩,Z3319⟩,⟨⟨(R u1 Z414 1),(R Z4932 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z7190 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3704⟩,⟨⟨Z694,(R Z5219 u87 87),Z694,Z694⟩,⟨(R u102 Z1961 102),(R Z6282 u116 116),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7704,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z4020⟩,⟨⟨Z980,(R (R Z5514 u26 26) u90 90),Z980,Z980⟩,⟨Z2144,(R Z6636 u44 44),Z2144,Z2144⟩,(R u127 Z3153 127),(R (R Z4354 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z5959,Z1402,Z1402⟩,⟨Z2381,(R Z6983 u70 70),Z2381,Z2381⟩,Z3437⟩,⟨⟨Z460,(R (R (R Z4978 u26 26) u76 76) u90 90),Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2661 36),(R Z7244 u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3760⟩,⟨⟨(R u15 Z741 15),Z5266,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2002,Z6448,Z2002,Z2002⟩,⟨(R Z2989 u26 26),Z7765,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u24 (R u22 Z1077 22) 24),(R (R Z5539 u26 26) u90 90),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2173,(R (R Z6714 u70 70) u82 82),Z2173,Z2173⟩,Z3200,(R (R Z4396 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4810 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,(R Z6011 u44 44),Z1447,Z1447⟩,⟨(R Z2475 u44 44),(R (R Z7006 u70 70) u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),(R Z5091 u87 87),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1808,(R Z6200 u82 82),Z1808,Z1808⟩,⟨(R u22 Z2771 22),(R Z7276 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3842⟩,⟨⟨(R u15 Z762 15),(R Z5431 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2047 36),Z6544,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3024 63),(R Z7827 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4140⟩,⟨⟨(R u22 Z1096 22),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2214 u44 44),Z6770,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3242 63),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1207 24),Z5820,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2300,(R (R Z6901 u70 70) u82 82),Z2300,Z2300⟩,(R u63 Z3269 63)⟩,⟨⟨Z353,(R Z4879 u112 112),Z353,Z353⟩,⟨(R u22 Z1515 22),(R Z6076 u70 70),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2537 113),Z7144,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3666⟩,⟨⟨(R u79 Z648 79),Z5177,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1896 u38 38),Z6242,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R Z7469 u44 44),Z2871,Z2871⟩,Z3883⟩,⟨⟨Z952,(R (R Z5495 u87 87) u112 112),Z952,Z952⟩,⟨Z2113,Z6600,Z2113,Z2113⟩,Z3113,Z4252⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4696 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1369,(R Z5853 u112 112),Z1369,Z1369⟩,⟨Z2354,(R Z6934 u70 70),Z2354,Z2354⟩,Z3326⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6131,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R Z7195 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3719⟩,⟨⟨Z703,(R (R Z5229 u26 26) u90 90),Z703,Z703⟩,⟨(R u102 Z1971 102),Z6312,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2932 49),Z7737,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4034 u112 112)⟩,⟨⟨Z986,(R (R Z5518 u26 26) u90 90),Z986,Z986⟩,⟨Z2154,(R Z6663 u116 116),Z2154,Z2154⟩,(R u127 Z3164 127),(R Z4366 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z4753 u87 87),Z141,Z141⟩,⟨Z1412,Z5966,Z1412,Z1412⟩,⟨(R u102 Z2392 102),(R (R Z6987 u44 44) u70 70),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3460⟩,⟨⟨(R Z484 u26 26),(R Z5010 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6172 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R Z7250 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3764⟩,⟨⟨(R u79 Z745 79),Z5297,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2022,Z6468,Z2022,Z2022⟩,⟨Z2994,(R Z7779 u116 116),Z2994,Z2994⟩,(R Z4112 u76 76)⟩,⟨⟨(R u22 Z1082 22),(R (R Z5561 u26 26) u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2177,(R Z6722 u70 70),Z2177,Z2177⟩,Z3212,(R (R (R Z4406 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4815 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6023,Z1471,Z1471⟩,⟨(R Z2479 u44 44),(R Z7026 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3579⟩,⟨⟨(R u79 Z555 79),(R Z5101 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1814 u100 100),(R Z6206 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2791 102),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3858⟩,⟨⟨(R u15 Z767 15),(R Z5441 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2054 u38 38),(R Z6552 u44 44),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3049 127),(R (R Z7847 u44 44) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4174 u112 112)⟩,⟨⟨(R u24 (R u22 Z1184 22) 24),(R (R Z5585 u26 26) u90 90),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2223,Z6784,Z2223,Z2223⟩,(R u127 Z3250 127),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1273,(R Z5832 u112 112),Z1273,Z1273⟩,⟨Z2319,(R (R Z6907 u70 70) u82 82),Z2319,Z2319⟩,(R u63 Z3274 63)⟩,⟨⟨Z397,(R Z4894 u112 112),Z397,Z397⟩,⟨Z1530,(R (R Z6084 u44 44) u70 70),Z1530,Z1530⟩,⟨Z2541,Z7162,Z2541,Z2541⟩,Z3683⟩,⟨⟨(R u79 Z659 79),Z5186,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1906 102),Z6254,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,(R Z7486 u116 116),Z2880,Z2880⟩,Z3984⟩,⟨⟨(R Z969 u87 87),(R (R Z5504 u87 87) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2130,(R Z6612 u44 44),Z2130,Z2130⟩,(R Z3122 u116 116),(R Z4324 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4710 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1389,(R Z5864 u112 112),Z1389,Z1389⟩,⟨Z2361,(R Z6939 u70 70),Z2361,Z2361⟩,Z3380⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1644,Z6140,Z1644,Z1644⟩,⟨(R u49 Z2610 49),(R Z7201 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨(R u15 Z726 15),(R (R Z5234 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z6411,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u113 Z2947 113),Z7747,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5524 u26 26) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2164,(R Z6676 u44 44),Z2164,Z2164⟩,Z3177,(R (R Z4374 u26 26) u90 90)⟩⟩,⟨⟨⟨Z173,(R (R Z4770 u26 26) u90 90),Z173,Z173⟩,⟨Z1427,Z5992,Z1427,Z1427⟩,⟨Z2401,(R Z6991 u70 70),Z2401,Z2401⟩,Z3493⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5047 u76 76) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u102 Z1755 102),(R Z6188 u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2731 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3774⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5420 u26 26) u87 87) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2028,Z6488,Z2028,Z2028⟩,⟨Z3005,(R Z7790 u44 44),Z3005,Z3005⟩,Z4122⟩,⟨⟨(R u24 (R u22 Z1088 22) 24),(R (R Z5565 u26 26) u90 90),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2183,(R Z6749 u82 82),Z2183,Z2183⟩,Z3223,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,(R (R Z4821 u26 26) u90 90),Z300,Z300⟩,⟨Z1482,(R (R Z6036 u70 70) u82 82),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z7042 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨Z579,(R (R Z5108 u26 26) u90 90),Z579,Z579⟩,⟨(R u36 Z1821 36),(R (R Z6215 u44 44) u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,(R Z7380 u116 116),Z2806,Z2806⟩,Z3863⟩,⟨⟨(R u79 Z792 79),(R Z5457 u87 87),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z2072 102),Z6563,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 Z3061 127),(R Z4196 u87 87)⟩,⟨⟨(R u24 Z1189 24),(R Z5689 u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2230,Z6841,Z2230,Z2230⟩,(R u127 Z3254 127),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4534,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5731,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2241,(R Z6853 u116 116),Z2241,Z2241⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z320 15),Z4827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,(R Z6056 u70 70),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z7127,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632⟩,⟨⟨(R u15 Z619 15),(R (R Z5114 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1830 36),(R (R Z6223 u82 82) u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2834 127),Z7442,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5463 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2096,Z6579,Z2096,Z2096⟩,(R Z3094 u44 44),Z4212⟩⟩,⟨⟨⟨Z35,Z4672,Z35,Z35⟩,⟨(R Z1285 u90 90),(R Z5843 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2344,Z2344⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6095 u70 70),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7183 u44 44) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3699⟩,⟨⟨Z690,(R Z5211 u87 87),Z690,Z690⟩,⟨(R u102 Z1955 102),Z6272,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2908 u88 88) u116 116),Z7653,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,(R (R Z3996 u26 26) u90 90)⟩,⟨⟨(R u24 Z976 24),(R (R Z5509 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2141,Z6624,Z2141,Z2141⟩,(R u63 Z3137 63),(R Z4344 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1399,(R Z5934 u44 44),Z1399,Z1399⟩,⟨(R Z2373 u38 38),(R Z6969 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3420⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1656 u88 88),(R Z6152 u44 44),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),(R Z7241 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R u15 Z734 15),Z5261,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1983,(R Z6431 u44 44),Z1983,Z1983⟩,⟨Z2976,Z7758,Z2976,Z2976⟩,(R Z4076 u76 76)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R Z5535 u26 26) u90 90),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2170,(R Z6688 u44 44),Z2170,Z2170⟩,Z3196,(R (R Z4392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4802 u87 87),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6004,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6999 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3538⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5059 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u36 Z1774 36),(R Z6196 u82 82),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2745 113),(R Z7263 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3828⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5428 u26 26) u87 87) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z2037 36),Z6536,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3016 u90 90),Z7814,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u22 Z1093 22),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2188,(R Z6762 u82 82),Z2188,Z2188⟩,(R u63 Z3235 63),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5749 u112 112),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z6884 u70 70) u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z341 79),(R Z4855 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1509 22),(R Z6067 u70 70),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2534 113),Z7133,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3644⟩,⟨⟨(R u79 Z645 79),Z5173,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R Z6228 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7454,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3880⟩,⟨⟨Z935,(R Z5486 u87 87),Z935,Z935⟩,⟨Z2109,(R Z6591 u116 116),Z2109,Z2109⟩,Z3100,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R Z5848 u112 112),Z1343,Z1343⟩,⟨Z2349,(R (R Z6916 u70 70) u82 82),Z2349,Z2349⟩,Z3320⟩,⟨⟨(R u1 Z415 1),(R Z4934 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z7191 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3706⟩,⟨⟨Z695,(R (R Z5222 u26 26) u90 90),Z695,Z695⟩,⟨(R u102 Z1962 102),Z6286,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2912,Z7734,Z2912,Z2912⟩,Z4024⟩,⟨⟨(R u24 Z982 24),(R (R Z5515 u26 26) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2145,(R Z6655 u44 44),Z2145,Z2145⟩,(R u127 Z3154 127),(R (R Z4356 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4740 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1403,Z5960,Z1403,Z1403⟩,⟨(R u102 Z2382 102),(R Z6984 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3452⟩,⟨⟨Z472,(R Z4980 u76 76),Z472,Z472⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),(R (R Z7245 u82 82) u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3761⟩,⟨⟨(R u79 Z742 79),(R Z5288 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2009,Z6455,Z2009,Z2009⟩,⟨(R Z2990 u26 26),Z7770,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u24 (R u22 Z1078 22) 24),(R (R Z5540 u26 26) u90 90),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2174,(R Z6716 u70 70),Z2174,Z2174⟩,Z3201,(R (R Z4400 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4811 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,(R Z6012 u44 44),Z1452,Z1452⟩,⟨(R Z2476 u44 44),(R Z7007 u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3561⟩,⟨⟨(R u15 Z525 15),(R Z5094 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1809,(R Z6202 u82 82),Z1809,Z1809⟩,⟨(R Z2774 u38 38),(R (R Z7278 u44 44) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3847⟩,⟨⟨(R u15 Z763 15),(R Z5432 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z2048 36),Z6547,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3025 63),(R (R Z7834 u44 44) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4160⟩,⟨⟨(R u24 Z1130 24),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2217,(R Z6776 u116 116),Z2217,Z2217⟩,(R u63 Z3247 63),(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z5824 u112 112),Z1235,Z1235⟩,⟨Z2301,(R (R Z6902 u70 70) u82 82),Z2301,Z2301⟩,(R u63 Z3270 63)⟩,⟨⟨(R u24 Z369 24),Z4880,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1516,(R Z6079 u70 70),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z7151,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3668⟩,⟨⟨(R u79 Z656 79),Z5178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1897,Z6244,Z1897,Z1897⟩,⟨(R u24 Z2872 24),(R Z7471 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3885⟩,⟨⟨(R Z964 u87 87),(R Z5496 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2115,Z6607,Z2115,Z2115⟩,Z3116,(R (R (R Z4314 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4700,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,(R Z5859 u112 112),Z1375,Z1375⟩,⟨Z2355,(R Z6935 u70 70),Z2355,Z2355⟩,Z3327⟩,⟨⟨(R u1 Z426 1),(R (R Z4955 u76 76) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6132,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3722⟩,⟨⟨Z716,(R (R (R Z5231 u26 26) u90 90) u112 112),Z716,Z716⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z6332 u44 44),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u113 Z2940 113),(R Z7738 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4048⟩,⟨⟨(R u24 Z989 24),(R (R Z5519 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2155,Z6667,Z2155,Z2155⟩,(R u127 Z3165 127),(R Z4368 u87 87)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4754 u26 26) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1413,Z5968,Z1413,Z1413⟩,⟨Z2393,(R Z6988 u70 70),Z2393,Z2393⟩,Z3465⟩,⟨⟨(R Z485 u26 26),(R (R Z5032 u76 76) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7251 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3765⟩,⟨⟨(R u79 Z746 79),(R Z5307 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2024,(R Z6474 u44 44),Z2024,Z2024⟩,⟨Z2997,(R Z7782 u44 44),Z2997,Z2997⟩,(R Z4114 u76 76)⟩,⟨⟨(R u22 Z1083 22),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2178,(R (R Z6728 u70 70) u116 116),Z2178,Z2178⟩,Z3215,(R (R (R Z4407 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4818 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1478,Z6028,Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R (R Z5102 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1815 u100 100),(R Z6208 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7285 u44 44) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3859⟩,⟨⟨(R u15 Z768 15),(R Z5442 u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z2059 102),Z6555,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3050 127),(R Z4176 u112 112)⟩,⟨⟨(R u24 (R u22 Z1185 22) 24),(R (R Z5586 u26 26) u90 90),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2224,(R Z6790 u116 116),Z2224,Z2224⟩,(R u127 Z3251 127),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4657 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1274,(R Z5834 u112 112),Z1274,Z1274⟩,⟨Z2327,(R (R Z6908 u70 70) u82 82),Z2327,Z2327⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4898 u112 112),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1536,(R Z6087 u70 70),Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R Z7166 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3684⟩,⟨⟨(R u79 Z660 79),(R Z5187 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6256,Z1911,Z1911⟩,⟨Z2888,Z7629,Z2888,Z2888⟩,(R Z3992 u87 87)⟩,⟨⟨Z970,(R (R Z5505 u87 87) u112 112),Z970,Z970⟩,⟨Z2131,Z6615,Z2131,Z2131⟩,(R u63 Z3125 63),(R Z4326 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4712 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1390,(R Z5870 u112 112),Z1390,Z1390⟩,⟨Z2364,(R (R Z6941 u44 44) u70 70),Z2364,Z2364⟩,Z3395⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1645,Z6144,Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z7236 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3743⟩,⟨⟨(R u15 Z727 15),Z5236,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R Z1976 u70 70) 102),Z6412,(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u113 Z2956 113),(R Z7751 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4064 u76 76) u87 87)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R Z5525 u26 26) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2165,(R (R Z6679 u44 44) u116 116),Z2165,Z2165⟩,Z3183,(R (R Z4376 u26 26) u90 90)⟩⟩,⟨⟨⟨Z179,Z4773,Z179,Z179⟩,⟨Z1429,Z5995,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6992 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3495⟩,⟨⟨(R Z507 u76 76),(R Z5049 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u102 Z1757 102),(R Z6191 u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2732 113),(R Z7255 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3808⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5423 u26 26) u87 87) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,Z6492,Z2029,Z2029⟩,⟨Z3012,(R Z7800 u116 116),Z3012,Z3012⟩,Z4124⟩,⟨⟨(R u24 (R u22 Z1089 22) 24),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2184,(R Z6753 u82 82),Z2184,Z2184⟩,Z3224,(R (R Z4411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1493,(R Z6038 u70 70),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z7043 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R Z587 u44 44),(R (R Z5110 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1822 36),(R (R Z6216 u44 44) u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2814 63),(R (R Z7389 u44 44) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5459 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6564,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u127 Z3062 127),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u24 Z1190 24),(R Z5694 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2236,(R Z6843 u44 44),Z2236,Z2236⟩,(R u127 Z3255 127),(R Z4498 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4536,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5742,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2271,(R Z6864 u44 44),Z2271,Z2271⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z328 79),(R Z4834 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1500,(R Z6058 u70 70),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z7128,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨(R u15 Z621 15),Z5122,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1831 36),(R (R Z6224 u82 82) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2837 127),Z7444,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5481 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,Z6580,Z2104,Z2104⟩,(R Z3095 u44 44),Z4224⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1286 u90 90),Z5845,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R (R Z6913 u70 70) u82 82),Z2345,Z2345⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4924 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6096 u70 70),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z7185 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3701⟩,⟨⟨Z691,(R Z5215 u87 87),Z691,Z691⟩,⟨(R u102 Z1956 102),(R Z6274 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2909 u88 88),(R Z7657 u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4000⟩,⟨⟨(R u24 Z977 24),(R (R Z5510 u26 26) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2142,Z6625,Z2142,Z2142⟩,(R u63 Z3139 63),(R Z4348 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4728,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,(R Z5955 u70 70),Z1400,Z1400⟩,⟨(R u102 Z2379 102),(R Z6980 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3432⟩,⟨⟨Z455,(R (R (R Z4976 u26 26) u76 76) u90 90),Z455,Z455⟩,⟨(R Z1657 u88 88),Z6155,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2655 36),(R Z7242 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3758⟩,⟨⟨(R u15 Z735 15),(R Z5264 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1989,(R Z6432 u44 44),Z1989,Z1989⟩,⟨Z2977,(R (R Z7760 u44 44) u116 116),Z2977,Z2977⟩,(R Z4080 u76 76)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z5537 u26 26) u90 90),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2171,Z6695,Z2171,Z2171⟩,Z3198,(R (R Z4393 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4806 u87 87),Z194,Z194⟩,⟨(R Z1445 u76 76),Z6007,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7000 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3542⟩,⟨⟨Z512,Z5068,Z512,Z512⟩,⟨Z1783,(R Z6198 u82 82),Z1783,Z1783⟩,⟨Z2753,(R (R Z7273 u44 44) u82 82),Z2753,Z2753⟩,Z3829⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5429 u26 26) u87 87) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,Z6539,Z2038,Z2038⟩,⟨(R Z3017 u90 90),(R Z7820 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R u22 Z1094 22),(R (R Z5578 u26 26) u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2189,Z6764,Z2189,Z2189⟩,(R u63 Z3237 63),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1199 24),Z5818,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6890 u70 70),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z344 79),Z4856,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,(R Z6068 u70 70),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z7136,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R Z5174 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1892 u38 38),(R Z6231 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2855 u87 87),(R Z7458 u116 116),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3881⟩,⟨⟨Z941,(R Z5487 u87 87),Z941,Z941⟩,⟨Z2110,Z6596,Z2110,Z2110⟩,Z3107,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1364,(R Z5849 u112 112),Z1364,Z1364⟩,⟨Z2351,(R (R Z6929 u70 70) u116 116),Z2351,Z2351⟩,Z3323⟩,⟨⟨(R u1 Z421 1),(R Z4935 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7192 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3716⟩,⟨⟨Z696,(R (R Z5224 u26 26) u90 90),Z696,Z696⟩,⟨(R u102 Z1964 102),Z6290,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2920 49),Z7735,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4028⟩,⟨⟨(R u24 Z983 24),(R (R Z5516 u26 26) u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2146,(R Z6656 u44 44),Z2146,Z2146⟩,(R u127 Z3162 127),(R Z4358 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4747 u76 76) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1404,(R Z5963 u82 82),Z1404,Z1404⟩,⟨(R u102 Z2383 102),(R Z6985 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3456⟩,⟨⟨(R Z482 u26 26),(R Z4989 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6168,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2667 36),(R Z7246 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3762⟩,⟨⟨(R u79 Z743 79),Z5289,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z6456,Z2015,Z2015⟩,⟨(R Z2991 u26 26),Z7775,(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u24 (R u22 Z1079 22) 24),(R (R Z5541 u26 26) u90 90),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2175,(R Z6720 u70 70),Z2175,Z2175⟩,Z3203,(R (R Z4404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4813 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1468,Z6015,Z1468,Z1468⟩,⟨(R Z2477 u44 44),(R (R Z7017 u44 44) u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3572⟩,⟨⟨(R u15 Z531 15),(R (R Z5098 u87 87) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1812 u100 100),(R Z6203 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),(R Z7279 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3848⟩,⟨⟨(R u15 Z764 15),(R (R Z5439 u87 87) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z2049 36),Z6548,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3037 63),(R Z7836 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4168⟩,⟨⟨Z1155,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1155,Z1155⟩,⟨Z2218,Z6780,Z2218,Z2218⟩,(R u127 Z3248 127),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1259 u26 26),(R Z5828 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,(R (R Z6905 u70 70) u82 82),Z2312,Z2312⟩,(R u63 Z3271 63)⟩,⟨⟨Z375,Z4884,Z375,Z375⟩,⟨(R u22 Z1520 22),(R Z6080 u70 70),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2539 113),(R Z7158 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3670⟩,⟨⟨(R u79 Z657 79),Z5184,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1899 102),Z6246,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2875 24),(R Z7482 u44 44),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z966 u87 87),(R Z5500 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2121,Z6608,Z2121,Z2121⟩,(R Z3118 u116 116),(R (R (R Z4316 u26 26) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4701,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,Z5861,Z1376,Z1376⟩,⟨Z2358,(R Z6936 u70 70),Z2358,Z2358⟩,Z3328⟩,⟨⟨(R u65 Z434 65),(R (R Z4963 u76 76) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R (R Z7199 u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3733⟩,⟨⟨(R Z719 u70 70),(R (R Z5232 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z6339 u116 116),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2943 113),Z7740,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4052 u76 76)⟩,⟨⟨Z1004,(R (R Z5520 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2156,Z6668,Z2156,Z2156⟩,(R u127 Z3166 127),(R (R Z4370 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4764 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1414,Z5984,Z1414,Z1414⟩,⟨(R u102 Z2394 102),(R (R Z6989 u70 70) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3467⟩,⟨⟨Z492,(R Z5034 u76 76),Z492,Z492⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6176 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2724,(R (R Z7252 u44 44) u82 82),Z2724,Z2724⟩,Z3771⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2025,(R Z6476 u44 44),Z2025,Z2025⟩,⟨Z3002,Z7786,Z3002,Z3002⟩,(R Z4116 u76 76)⟩,⟨⟨(R u22 Z1086 22),(R (R Z5563 u26 26) u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2179,(R Z6729 u70 70),Z2179,Z2179⟩,Z3218,(R (R (R Z4408 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R Z4819 u26 26) u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1479,(R Z6032 u70 70),Z1479,Z1479⟩,⟨(R u49 Z2518 49),(R (R Z7029 u44 44) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R (R Z5104 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,(R Z6211 u82 82),Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R (R Z7286 u44 44) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3860⟩,⟨⟨(R u79 Z786 79),(R Z5443 u87 87),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2060 102),Z6556,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z3051 127),Z4180⟩,⟨⟨(R u24 (R u22 Z1186 22) 24),Z5606,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2225,Z6791,Z2225,Z2225⟩,(R u127 Z3252 127),Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4658 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1280,Z5836,Z1280,Z1280⟩,⟨Z2328,(R (R Z6909 u70 70) u82 82),Z2328,Z2328⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z401 u70 70),(R Z4900 u112 112),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1542,(R Z6088 u70 70),Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z7169,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3686⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨Z1923,Z6264,Z1923,Z1923⟩,⟨Z2899,Z7643,Z2899,Z2899⟩,(R (R Z3993 u26 26) u90 90)⟩,⟨⟨(R u24 Z971 24),(R Z5506 u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2134,Z6616,Z2134,Z2134⟩,(R u63 Z3126 63),(R Z4328 u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4716 u112 112),Z88,Z88⟩,⟨Z1392,(R Z5886 u82 82),Z1392,Z1392⟩,⟨Z2367,(R (R Z6943 u70 70) u116 116),Z2367,Z2367⟩,Z3412⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1653 u88 88),Z6147,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),(R Z7238 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3745⟩,⟨⟨(R u15 Z730 15),Z5244,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z7753,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2166,(R (R Z6680 u44 44) u116 116),Z2166,Z2166⟩,Z3189,(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4781,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1438,Z5996,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6996 u44 44) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3496⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5051 u76 76) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1762 u100 100),(R Z6192 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2733 113),(R Z7258 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3810⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5424 u26 26) u87 87) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨(R Z3013 u90 90),Z7804,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4130 u87 87)⟩,⟨⟨(R u24 (R u22 Z1090 22) 24),(R (R Z5569 u26 26) u90 90),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2185,(R Z6754 u82 82),Z2185,Z2185⟩,Z3226,(R (R Z4412 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z4823 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1495,(R Z6040 u70 70),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z7047 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1824 36),(R Z6219 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2815 63),(R Z7395 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5460 u87 87) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z6568,Z2083,Z2083⟩,(R u127 Z3063 127),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u24 Z1191 24),(R Z5702 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2237,(R Z6845 u116 116),Z2237,Z2237⟩,(R u127 Z3257 127),(R Z4500 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5743 u112 112),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6866 u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3264⟩,⟨⟨(R u79 Z331 79),Z4835,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1504,(R Z6063 u70 70),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z7131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639⟩,⟨⟨(R u15 Z622 15),Z5147,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1834 36),(R Z6226 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2840 127),Z7446,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3878⟩,⟨⟨(R Z888 u26 26),(R (R Z5484 u87 87) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2107,(R Z6584 u44 44),Z2107,Z2107⟩,(R Z3096 u44 44),Z4228⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4678 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,Z5846,Z1287,Z1287⟩,⟨Z2347,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2347,Z2347⟩,Z3317⟩,⟨⟨Z406,(R Z4926 u76 76),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6099 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7186 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3703⟩,⟨⟨Z693,(R (R Z5218 u87 87) u112 112),Z693,Z693⟩,⟨(R u102 Z1958 102),(R Z6276 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7670 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4004⟩,⟨⟨Z979,(R (R Z5513 u26 26) u90 90),Z979,Z979⟩,⟨Z2143,Z6628,Z2143,Z2143⟩,(R u63 Z3140 63),(R Z4352 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4736 u76 76) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,(R Z5956 u70 70),Z1401,Z1401⟩,⟨Z2380,(R Z6982 u70 70),Z2380,Z2380⟩,Z3434⟩,⟨⟨Z459,(R (R (R Z4977 u26 26) u76 76) u90 90),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2657 36),(R (R Z7243 u44 44) u82 82),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3759⟩,⟨⟨(R u15 Z737 15),Z5265,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2001,(R Z6439 u116 116),Z2001,Z2001⟩,⟨Z2986,(R Z7762 u44 44),Z2986,Z2986⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z1075 u87 87),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,Z3199,(R (R Z4395 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4809 u87 87) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6008,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7004 u44 44) u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3545⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1791,(R Z6199 u82 82),Z1791,Z1791⟩,⟨(R u22 Z2768 22),(R (R Z7275 u82 82) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3830⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5430 u26 26) u87 87) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,Z6540,Z2039,Z2039⟩,⟨Z3018,(R (R Z7824 u44 44) u116 116),Z3018,Z3018⟩,(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u22 Z1095 22),(R (R Z5580 u26 26) u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2212 u44 44),Z6769,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3239 63),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4636 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1200 24),(R Z5819 u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6899 u70 70),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z349 u87 87),Z4857,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u22 Z1514 22),(R Z6071 u70 70),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2536 113),Z7139,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3665⟩,⟨⟨(R u79 Z647 79),Z5176,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1893 u38 38),(R Z6232 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2869 24),Z7459,(R u24 Z2869 24),(R u24 Z2869 24)⟩,Z3882⟩,⟨⟨Z951,(R Z5491 u87 87),Z951,Z951⟩,⟨Z2112,Z6597,Z2112,Z2112⟩,Z3109,Z4244⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4694 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1366,Z5852,Z1366,Z1366⟩,⟨Z2352,(R Z6930 u70 70),Z2352,Z2352⟩,Z3324⟩,⟨⟨(R u1 Z423 1),(R Z4936 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6106,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z7193 u82 82),Z2594,Z2594⟩,Z3718⟩,⟨⟨Z697,(R (R Z5228 u26 26) u90 90),Z697,Z697⟩,⟨(R u102 Z1967 102),Z6292,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2921 49),(R Z7736 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4032⟩,⟨⟨Z985,(R (R (R Z5517 u26 26) u90 90) u112 112),Z985,Z985⟩,⟨Z2153,Z6659,Z2153,Z2153⟩,(R u127 Z3163 127),(R Z4360 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4748 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,(R Z5964 u82 82),Z1411,Z1411⟩,⟨(R u102 Z2391 102),(R Z6986 u70 70),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3458⟩,⟨⟨(R Z483 u26 26),(R Z5009 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6170 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7248 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),Z5293,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,Z6460,Z2016,Z2016⟩,⟨Z2992,(R Z7777 u44 44),Z2992,Z2992⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R u24 (R u22 Z1080 22) 24),(R (R Z5559 u26 26) u90 90),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2176,(R Z6721 u70 70),Z2176,Z2176⟩,Z3210,(R (R (R Z4405 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4814 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,(R Z6019 u116 116),Z1470,Z1470⟩,⟨Z2478,(R Z7020 u70 70),Z2478,Z2478⟩,Z3575⟩,⟨⟨(R u79 Z551 79),(R Z5099 u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1813 u100 100),(R Z6204 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),(R (R Z7283 u44 44) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3854⟩,⟨⟨(R u15 Z765 15),(R Z5440 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2050,(R Z6551 u44 44),Z2050,Z2050⟩,⟨(R u127 Z3045 127),(R Z7845 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4172⟩,⟨⟨(R u24 (R u22 Z1183 22) 24),(R (R Z5584 u26 26) u90 90),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,(R u127 Z3249 127),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1260 u26 26),Z5830,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R (R Z6906 u70 70) u82 82),Z2318,Z2318⟩,(R u63 Z3272 63)⟩,⟨⟨Z386,(R Z4885 u112 112),Z386,Z386⟩,⟨Z1529,(R (R Z6083 u44 44) u70 70),Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z7159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3680⟩,⟨⟨(R u79 Z658 79),Z5185,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1900 102),Z6248,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2878 24),Z7485,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3982⟩,⟨⟨Z967,(R (R Z5503 u87 87) u112 112),Z967,Z967⟩,⟨Z2125,(R Z6611 u44 44),Z2125,Z2125⟩,(R Z3119 u116 116),(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1382,(R Z5863 u112 112),Z1382,Z1382⟩,⟨Z2360,(R Z6937 u70 70),Z2360,Z2360⟩,Z3372⟩,⟨⟨(R u65 Z437 65),(R (R Z4964 u76 76) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1629,Z6139,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z7200 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3735⟩,⟨⟨(R Z721 u70 70),(R (R Z5233 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 (R Z1974 u70 70) 102),Z6348,(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u113 Z2946 113),Z7744,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4056 u76 76)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5521 u26 26) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2163,(R Z6675 u44 44),Z2163,Z2163⟩,Z3175,(R (R Z4372 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4769 u87 87),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1425,Z5991,Z1425,Z1425⟩,⟨(R Z2397 u112 112),(R Z6990 u70 70),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3488⟩,⟨⟨Z503,(R Z5035 u76 76),Z503,Z503⟩,⟨(R Z1737 u38 38),(R Z6184 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),(R Z7253 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3773⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5419 u26 26) u87 87) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2027,(R Z6483 u116 116),Z2027,Z2027⟩,⟨Z3003,(R (R Z7788 u44 44) u116 116),Z3003,Z3003⟩,(R Z4120 u76 76)⟩,⟨⟨(R u24 (R u22 Z1087 22) 24),(R (R Z5564 u26 26) u90 90),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2182,(R Z6748 u82 82),Z2182,Z2182⟩,Z3221,(R (R Z4409 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4820 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1481,(R (R Z6034 u70 70) u82 82),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R Z7034 u70 70) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩,⟨⟨(R Z562 u76 76),(R (R Z5107 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1819 36),(R Z6212 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2801 u86 86),(R (R Z7290 u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3861⟩,⟨⟨(R u79 Z787 79),(R Z5452 u87 87),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2066,(R Z6559 u116 116),Z2066,Z2066⟩,(R u127 Z3057 127),Z4188⟩,⟨⟨(R u24 Z1187 24),(R Z5647 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2229,Z6839,Z2229,Z2229⟩,(R u127 Z3253 127),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4660 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u90 90),Z5838,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,(R (R Z6910 u70 70) u82 82),Z2342,Z2342⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4901,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6091 u70 70) u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R Z7173 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3690⟩,⟨⟨Z678,(R (R (R Z5208 u26 26) u87 87) u90 90),Z678,Z678⟩,⟨(R u102 Z1951 102),Z6266,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2906 u116 116),Z7645,(R Z2906 u116 116),(R Z2906 u116 116)⟩,(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z974,(R Z5507 u87 87),Z974,Z974⟩,⟨Z2135,(R Z6619 u116 116),Z2135,Z2135⟩,(R u63 Z3127 63),(R Z4338 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4718 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1393,Z5902,Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R Z6944 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1654 u88 88),Z6148,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),(R Z7239 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3746⟩,⟨⟨(R u15 Z731 15),Z5245,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,Z6420,Z1978,Z1978⟩,⟨Z2961,(R Z7754 u44 44),Z2961,Z2961⟩,(R (R (R Z4068 u26 26) u76 76) u90 90)⟩,⟨⟨(R u22 Z1025 22),(R (R Z5529 u26 26) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2167,(R Z6683 u44 44),Z2167,Z2167⟩,Z3194,(R (R Z4389 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4799 u26 26) u87 87) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5999,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6997 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3498⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5052 u76 76) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3814⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5425 u26 26) u87 87) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z2035 36),Z6504,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3014 u90 90),Z7807,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4132 u87 87)⟩,⟨⟨(R u24 (R u22 Z1091 22) 24),(R (R Z5571 u26 26) u90 90),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2186,(R Z6755 u82 82),Z2186,Z2186⟩,(R u63 Z3232 63),(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4824 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1496,(R Z6042 u70 70),Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R (R Z7048 u44 44) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619⟩,⟨⟨(R Z590 u44 44),(R (R Z5112 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1825 36),(R Z6220 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2820 63),(R Z7439 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5461 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z6572,Z2084,Z2084⟩,Z3071,Z4204⟩,⟨⟨(R u24 Z1192 24),(R Z5728 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2238,Z6849,Z2238,Z2238⟩,(R u127 Z3258 127),Z4504⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18551 ok18551)
