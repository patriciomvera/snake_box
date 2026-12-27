import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s22206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449580) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 105014501474342) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 945837291111841812) (lf 139103053766813) (lf 139103053766813)) (lf 3162419)) (node (node (lf 9597722763) (lf 136353133035564) (lf 9597722763) (lf 9597722763)) (node (lf 16980074653) (lf 945866978798223434) (lf 16980074653) (lf 16980074653)) (node (lf 7449944167) (lf 1062939679261524004) (lf 7449944167) (lf 7449944167)) (lf 3449251)) (node (node (lf 12282159251) (lf 1135026966556016730) (lf 12282159251) (lf 12282159251)) (node (lf 8634004080183119200394) (lf 8117306057544056471560) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727329415221) (lf 1062950674377506872) (lf 68727329415221) (lf 68727329415221)) (lf 16912769148)) (node (node (lf 2214830105) (lf 105012756643852) (lf 2214830105) (lf 2214830105)) (node (lf 135804250415303) (lf 765688910251900940) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 990907372917112912) (lf 1007735) (lf 1007735)) (lf 16643981336))) (node (node (node (lf 1335435) (lf 1638464) (lf 1335435) (lf 1335435)) (node (lf 101716973740197) (lf 122607492431922) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843423) (lf 6789167521225479897124) (lf 1843423) (lf 1843423)) (lf 3227973)) (node (node (lf 112710479093899) (lf 1008918478797406260) (lf 112710479093899) (lf 112710479093899)) (node (lf 565315) (lf 1004423677276291154) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 91266444984358) (lf 7315742795) (lf 7315742795)) (lf 107214597963800)) (node (node (lf 3959660571) (lf 9150593986731289870426) (lf 3959660571) (lf 3959660571)) (node (lf 61028197556295) (lf 828737102790721544) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880247) (lf 972878681561825336) (lf 16577880247) (lf 16577880247)) (lf 927848738104918074)) (node (node (lf 1466531) (lf 909832138022010900) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 891789699013197836) (lf 66526426882073) (lf 66526426882073)) (lf 1958079) (lf 119860189937688))) (node (node (node (lf 9463472261) (lf 15034056800) (lf 9463472261) (lf 9463472261)) (node (lf 135801968418967) (lf 108858027065412) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 7453313358275015016484) (lf 942187) (lf 942187)) (lf 3359063)) (node (node (lf 1319049) (lf 119860189937728) (lf 1319049) (lf 1319049)) (node (lf 127008023060679) (lf 122610311397468) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399517228) (lf 828755796904312874) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 10940022812)) (node (node (lf 86322065875085) (lf 972852292678778888) (lf 86322065875085) (lf 86322065875085)) (node (lf 133605361377491) (lf 6051198665889813790732) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315055288) (lf 1062960569982206020) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 117661435977814)) (node (node (lf 100066766635142) (lf 122605479559188) (lf 100066766635142) (lf 100066766635142)) (node (lf 67626072694859) (lf 8117306064141126238228) (lf 67626072694859) (lf 67626072694859)) (lf 3187075) (lf 13691486236))) (node (node (node (lf 13355835527) (lf 109963242799148) (lf 13355835527) (lf 13355835527)) (node (lf 136351858475188) (lf 14966128708) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990819) (lf 891802891542118436) (lf 1990819) (lf 1990819)) (lf 3309923)) (node (node (lf 1220629) (lf 1008923977697722454) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 7969624018563054534664) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1062942978333311018) (lf 1958125) (lf 1958125)) (lf 13087719478)) (node (node (lf 778263) (lf 76972189843468) (lf 778263) (lf 778263)) (node (lf 5570600981) (lf 738667311682322444) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 909835984165224518) (lf 16846250171) (lf 16846250171)) (lf 1135026965952036954)) (node (node (lf 59926403964965) (lf 990882084351082532) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 8117396136133673811988) (lf 1810525) (lf 1810525)) (lf 3391773) (lf 8043744272225569259548)))) (node (node (node (node (lf 155655) (lf 1638446) (lf 155655) (lf 155655)) (node (lf 8929061900174174208146) (lf 122606955561002) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103053652125) (lf 945837293393559572) (lf 139103053652125) (lf 139103053652125)) (lf 3359035)) (node (node (lf 11476787339) (lf 1008926169741606956) (lf 11476787339) (lf 11476787339)) (node (lf 16912957596) (lf 111063493050442) (lf 16912957596) (lf 16912957596)) (node (lf 16040911047) (lf 765703200681836582) (lf 16040911047) (lf 16040911047)) (lf 3375485)) (node (node (lf 14429905047) (lf 8265105228598277226574) (lf 14429905047) (lf 14429905047)) (node (lf 121509793849485) (lf 6789149491433807593480) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528306044981) (lf 891813888269008952) (lf 66528306044981) (lf 66528306044981)) (lf 878304193998700596)) (node (node (lf 6509830169) (lf 860278798225293332) (lf 6509830169) (lf 6509830169)) (node (lf 135804116066455) (lf 828739302619283468) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105591) (lf 129749620686928) (lf 2105591) (lf 2105591)) (lf 123151745122328))) (node (node (node (lf 7158066364012550996100) (lf 14630469696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416622741) (lf 891817741928415288) (lf 12416622741) (lf 12416622741)) (node (lf 1843297) (lf 765702101975515172) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 918820095354028164) (lf 927841584031465526) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1630403) (lf 1062964968028889170) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 945847188998209574) (lf 16846266603) (lf 16846266603)) (lf 13423370264)) (node (node (lf 10537361547) (lf 105013293342740) (lf 10537361547) (lf 10537361547)) (node (lf 1071978770998050958) (lf 8707691939896383438856) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 1062950674377801784) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014320964337722)) (node (node (lf 10773348927598900822020) (lf 1004418175557320724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66526963769369) (lf 8707773006888699510796) (lf 66526963769369) (lf 66526963769369)) (lf 8658067553) (lf 117661435084824))) (node (node (node (lf 11074117765) (lf 119860592590926) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651826838) (lf 122609103093828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 828752498369429540) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 5570207763) (lf 123158993305664) (lf 5570207763) (lf 5570207763)) (node (lf 8486466157489772093634) (lf 14966227048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726093) (lf 93465468239914) (lf 15906726093) (lf 15906726093)) (lf 109962102800412)) (node (node (lf 14832345243) (lf 74773770788872) (lf 14832345243) (lf 14832345243)) (node (lf 1089990970954113218) (lf 7969660049559096819724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 7785283652) (lf 2056315) (lf 2056315)) (lf 138552156905596)) (node (node (lf 1035927981061849222) (lf 1004400584444756004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138003542139091) (lf 747678906567671828) (lf 138003542139091) (lf 138003542139091)) (lf 3318163) (lf 819740897712652316))) (node (node (node (lf 7305658333200028598407) (lf 13422297132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11585104751532957909018) (lf 12818743364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 891802893958037540) (lf 7852597349) (lf 7852597349)) (lf 3228009)) (node (node (lf 3556974613) (lf 1135026966287581274) (lf 3556974613) (lf 3556974613)) (node (lf 12175328513094792527882) (lf 6789068426640514777096) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 8707691962986127622194) (lf 7852679251) (lf 7852679251)) (lf 1638595)) (node (node (lf 1319055) (lf 909804096918732812) (lf 1319055) (lf 1319055)) (node (lf 5973254165) (lf 6789149493632830849036) (lf 5973254165) (lf 5973254165)) (node (lf 68727329366109) (lf 945864781184254022) (lf 68727329366109) (lf 68727329366109)) (lf 10469212184)) (node (node (lf 11142328850567594852366) (lf 122606553301028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389369947) (lf 891794094777991188) (lf 8389369947) (lf 8389369947)) (lf 3408159) (lf 376876)))) (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (node (lf 64325255864371) (lf 990885382885965866) (lf 64325255864371) (lf 64325255864371)) (node (lf 9298167940976811278492) (lf 1062930883168501780) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3375425)) (node (node (lf 13624500363) (lf 981884780365135918) (lf 13624500363) (lf 13624500363)) (node (lf 516151) (lf 122609103437898) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 828753595465138214) (lf 15503777959) (lf 15503777959)) (lf 3539325)) (node (node (lf 48932092846101) (lf 9150566958536455831630) (lf 48932092846101) (lf 48932092846101)) (node (lf 120960038027404) (lf 7305676339897124077576) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147479) (lf 909828286778523704) (lf 8121147479) (lf 8121147479)) (lf 109964250497078)) (node (node (lf 1843361) (lf 860285395295158292) (lf 1843361) (lf 1843361)) (node (lf 9076798002144061472918) (lf 8707691942095406694412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 129750157590632) (lf 2056439) (lf 2056439)) (lf 112162400288792))) (node (node (node (lf 2483101701) (lf 13826064462) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 945860937456959544) (lf 1499191) (lf 1499191)) (node (lf 141302345474265) (lf 765702104391434276) (lf 141302345474265) (lf 141302345474265)) (lf 3195211)) (node (node (lf 1171591) (lf 8265105215404137693238) (lf 1171591) (lf 1171591)) (node (lf 1630279) (lf 122609640308818) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 801734196724121642) (lf 16040943787) (lf 16040943787)) (lf 117658683621400)) (node (node (lf 14698111123) (lf 860277697908342792) (lf 14698111123) (lf 14698111123)) (node (lf 184724396580942) (lf 74774575874056) (lf 184724396580942) (lf 184724396580942)) (node (lf 66528305946681) (lf 945864778902454340) (lf 66528305946681) (lf 66528305946681)) (lf 123156241842240)) (node (node (lf 125356406513826) (lf 990873288258060308) (lf 125356406513826) (lf 125356406513826)) (node (lf 136904298930377) (lf 1062926485121990668) (lf 136904298930377) (lf 136904298930377)) (lf 8657838145) (lf 1008923970718318616))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 122609640030276) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 909817289648930852) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 12013707411) (lf 117661436018774) (lf 12013707411) (lf 12013707411)) (node (lf 8486466157489704943750) (lf 5460866824533992112136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 8707755008982864412714) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 963877533110681628)) (node (node (lf 121506572181645) (lf 666609717040283660) (lf 121506572181645) (lf 121506572181645)) (node (lf 8929206034056095482002) (lf 6567779557548658819084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 115456506216516) (lf 8255135803) (lf 8255135803)) (lf 1135020368882270286)) (node (node (lf 58827831894059) (lf 122606552907812) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003542139035) (lf 765693307493105684) (lf 138003542139035) (lf 138003542139035)) (lf 3244301) (lf 981894680399265820))) (node (node (node (lf 1188963496369373188) (lf 119852807749676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16845856947) (lf 945864779774967878) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 909817292467552292) (lf 7315693637) (lf 7315693637)) (lf 3195245)) (node (node (lf 98966046916740) (lf 1008919579919646798) (lf 98966046916740) (lf 98966046916740)) (node (lf 129206509478091) (lf 666607519426314248) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 1062947375842721842) (lf 16577880243) (lf 16577880243)) (lf 14362632278)) (node (node (lf 1269903) (lf 972854491702034444) (lf 1269903) (lf 1269903)) (node (lf 7852498965) (lf 747674510937079820) (lf 7852498965) (lf 7852498965)) (node (lf 14020102025498824900700) (lf 945866977925791818) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 1008892084880637976)) (node (node (lf 30240126951443) (lf 105014501081126) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510321693) (lf 972858889278619668) (lf 6510321693) (lf 6510321693)) (lf 3227941) (lf 524332)))) (node (node (node (node (lf 1204359) (lf 12482773050) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 122606955954218) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 7305658340891777351716) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 1206988890263601156) (lf 136353133035566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1441187619047669792) (lf 14966227024) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1621361843598311524) (lf 828753597881057318) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506559)) (node (node (lf 84628054252196339615170568) (lf 8265123247394833252438) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1695823) (lf 765686710423339016) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1062950674377605176) (lf 16712130791) (lf 16712130791)) (lf 1008913531129298998)) (node (node (lf 417827) (lf 81370236354580) (lf 417827) (lf 417827)) (node (lf 8120901719) (lf 76971183210508) (lf 8120901719) (lf 8120901719)) (lf 2023663) (lf 13690732568))) (node (node (node (lf 4630618117) (lf 16913072252) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 105015709335608) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 801730898994544676) (lf 843877) (lf 843877)) (lf 3244369)) (node (node (lf 1171593) (lf 1008916280176803898) (lf 1171593) (lf 1171593)) (node (lf 12027736550504384708614) (lf 122610042962008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 7453313361573549899818) (lf 1941613) (lf 1941613)) (lf 123158389325848)) (node (node (lf 8043618171440365453450) (lf 74773166587912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728595) (lf 945830696323792904) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 111056043720772) (lf 136905775325369) (lf 136905775325369)) (lf 123158725419104)) (node (node (lf 30239724199943) (lf 1062930883168428052) (lf 30239724199943) (lf 30239724199943)) (node (lf 1117015867454570696) (lf 7305649324896429572116) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105593) (lf 1117015860944044056))) (node (node (node (lf 10134560903) (lf 102258474074156) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023605) (lf 120952655151172) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 90166933356580) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 12013756563) (lf 138552156946556) (lf 12013756563) (lf 12013756563)) (node (lf 13490503816) (lf 6789032397843495747592) (lf 13490503816) (lf 13490503816)) (node (lf 1958119) (lf 945849388021465130) (lf 1958119) (lf 1958119)) (lf 1335340)) (node (node (lf 270359) (lf 860278797688422412) (lf 270359) (lf 270359)) (node (lf 6241804357) (lf 7453223273088327909388) (lf 6241804357) (lf 6241804357)) (node (lf 16980598971) (lf 7785480260) (lf 16980598971) (lf 16980598971)) (lf 1117010368419266646)) (node (node (lf 128654337392778) (lf 1004418176631062564) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191345281055680184474) (lf 828743699860488212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408153) (lf 1117004868243882012))) (node (node (node (lf 1138699) (lf 117661166649388) (lf 1138699) (lf 1138699)) (node (lf 138001260044443) (lf 990900776048754758) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 90167738761252) (lf 6778560549) (lf 6778560549)) (lf 3482023)) (node (node (lf 3691192343) (lf 1008923977966157910) (lf 3691192343) (lf 3691192343)) (node (lf 129207314800843) (lf 738665110243147784) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126035163082014898) (lf 945857082321043512) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 15033720928)) (node (node (lf 1826967) (lf 76972794044428) (lf 1826967) (lf 1826967)) (node (lf 103367511432038939215052822) (lf 7305676342096147333132) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606910172) (lf 945866980207509578) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 524312)) (node (node (lf 92487031319405306755432466) (lf 990896932522786854) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103322218715) (lf 7748524305053594992660) (lf 139103322218715) (lf 139103322218715)) (lf 3162411) (lf 14362001452))))) (node (node (node (node (node (lf 90117) (lf 12080021550) (lf 90117) (lf 90117)) (node (lf 6863008549520194945170) (lf 122606687518758) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103322218701) (lf 81371645739028) (lf 139103322218701) (lf 139103322218701)) (lf 3309875)) (node (node (lf 10403029131) (lf 138552156323884) (lf 10403029131) (lf 10403029131)) (node (lf 16980025501) (lf 1004418179181199434) (lf 16980025501) (lf 16980025501)) (node (lf 7047274567) (lf 90167738957860) (lf 7047274567) (lf 7047274567)) (lf 3506553)) (node (node (lf 14429642899) (lf 1117015866581385312) (lf 14429642899) (lf 14429642899)) (node (lf 8634058123378647646346) (lf 738665112659066888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 101162854940728) (lf 8389599349) (lf 8389599349)) (lf 16913031292)) (node (node (lf 4362346525) (lf 76973599350796) (lf 4362346525) (lf 4362346525)) (node (lf 119311441649815) (lf 828739301813977100) (lf 119311441649815) (lf 119311441649815)) (node (lf 974943) (lf 115456506216528) (lf 974943) (lf 974943)) (lf 4295327768))) (node (node (node (lf 1597579) (lf 1671232) (lf 1597579) (lf 1597579)) (node (lf 12148170917) (lf 105015306780722) (lf 12148170917) (lf 12148170917)) (node (lf 1827035) (lf 765702101170208804) (lf 1827035) (lf 1827035)) (lf 3293509)) (node (node (lf 10537246853) (lf 1135019268364009524) (lf 10537246853) (lf 10537246853)) (node (lf 581699) (lf 115461539561554) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 91267250290726) (lf 7315742763) (lf 7315742763)) (lf 107214866432024)) (node (node (lf 6107144219) (lf 9298167939321234718810) (lf 6107144219) (lf 6107144219)) (node (lf 131405532717255) (lf 7305739390291907379208) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 8707836081472738623544) (lf 16577781975) (lf 16577781975)) (lf 963877535123947578)) (node (node (lf 1351717) (lf 909808494965243924) (lf 1351717) (lf 1351717)) (node (lf 8120967257) (lf 8707754992490189996044) (lf 8120967257) (lf 8120967257)) (lf 9445859000902036996286) (lf 123158724870168))) (node (node (node (lf 10000343173) (lf 16644669560) (lf 10000343173) (lf 10000343173)) (node (lf 7010591510958326464662) (lf 122608834625604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942147) (lf 828752496758816804) (lf 942147) (lf 942147)) (lf 3408215)) (node (node (lf 87970460827784) (lf 123158724870208) (lf 87970460827784) (lf 87970460827784)) (node (lf 118210990497927) (lf 129755190755432) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788191944845590572) (lf 8707691958588081111082) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 13087506460)) (node (node (lf 10537361557) (lf 1004421473286946824) (lf 10537361557) (lf 10537361557)) (node (lf 120410953375891) (lf 6272559594774731063308) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905708208312) (lf 111058459639876) (lf 136905708208312) (lf 136905708208312)) (lf 119860459233370)) (node (node (lf 126456052375714) (lf 860278799299035172) (lf 126456052375714) (lf 126456052375714)) (node (lf 104576584825608357357961242) (lf 738671709728833556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 1008905279020367916) (lf 11208417415) (lf 11208417415)) (node (lf 16644513974) (lf 129755190755396) (lf 16644513974) (lf 16644513974)) (node (lf 8929278100447367282850) (lf 8117459195324550135844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342691)) (node (node (lf 29139004497941) (lf 1117010368754810966) (lf 29139004497941) (lf 29139004497941)) (node (lf 58829979639883) (lf 630578721601978376) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105581) (lf 7305739413381651562546) (lf 2105581) (lf 2105581)) (lf 1335360)) (node (node (lf 86441664369572614215221262) (lf 122604942295052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7852417045) (lf 8707601870102859120652) (lf 7852417045) (lf 7852417045)) (node (lf 16846119099) (lf 945864778902536262) (lf 16846119099) (lf 16846119099)) (lf 1117015863829921888)) (node (node (lf 59926403964941) (lf 105014367158308) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510321755) (lf 828743702276407316) (lf 6510321755) (lf 6510321755)) (lf 3490077) (lf 8265123215508996046876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1671214) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 1004418177033715754) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232520908) (lf 972858891157831700) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391803)) (node (node (lf 13624270987) (lf 1117012562409111596) (lf 13624270987) (lf 13624270987)) (node (lf 16912908444) (lf 1062960569982378058) (lf 16912908444) (lf 16912908444)) (node (lf 16040911015) (lf 7305676356389798494246) (lf 16040911015) (lf 16040911015)) (lf 3391869)) (node (node (lf 963870385950048390) (lf 9150548944137946316878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 130305886871693) (lf 8707610875103090622472) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121131061) (lf 8707755016679445807160) (lf 8121131061) (lf 8121131061)) (lf 963877534721294388)) (node (node (lf 6510092321) (lf 1004393986301149204) (lf 6510092321) (lf 6510092321)) (node (lf 9076798002144061571270) (lf 7748461250260765179916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105583) (lf 972892976018292818) (lf 2105583) (lf 2105583)) (lf 136347495268376))) (node (node (node (lf 1089541) (lf 15033172032) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 909832140437930040) (lf 101716973625493) (lf 101716973625493)) (node (lf 106390194929471084095537232) (lf 7969759141945038684196) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3227975)) (node (node (lf 1171471) (lf 981884780365217846) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 1062972121699680338) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 8707836071577133973542) (lf 15906726091) (lf 15906726091)) (lf 13691543576)) (node (node (lf 12550643867) (lf 12818571332) (lf 12550643867) (lf 12550643867)) (node (lf 1071978770998018190) (lf 828737106011947016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 101162855235640) (lf 2039929) (lf 2039929)) (lf 13423108160)) (node (node (lf 88255274414894044026257412) (lf 972858889748545556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 123709622509769) (lf 76972793921548) (lf 123709622509769) (lf 123709622509769)) (lf 8658067521) (lf 123158993305624))) (node (node (node (lf 11074183301) (lf 123159127523406) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 14965932100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 5570453523) (lf 136353133035584) (lf 5570453523) (lf 5570453523)) (node (lf 7896134315035445444742) (lf 129755190820972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 1062942977796112426) (lf 16980484325) (lf 16980484325)) (lf 109964250284060)) (node (node (lf 10805813397) (lf 105012488208392) (lf 10805813397) (lf 10805813397)) (node (lf 981902380672499858) (lf 8707529812508821061644) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615731) (lf 972892974139195460) (lf 8389615731) (lf 8389615731)) (lf 963883583041880142)) (node (node (lf 1400875) (lf 860288694903832612) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 7748380189865518874644) (lf 121510733439131) (lf 121510733439131)) (lf 3211529) (lf 109961632284700))) (node (node (node (lf 1122313) (lf 13690732588) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957843482) (lf 7785406532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 909817290051633188) (lf 7047258181) (lf 7047258181)) (lf 3309929)) (node (node (lf 810733704834072708) (lf 1117015866312949856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12175328519691862294538) (lf 666607516205088776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 97864320057394) (lf 7852679219) (lf 7852679219)) (lf 1671331)) (node (node (lf 1564833) (lf 945832893937762316) (lf 1564833) (lf 1564833)) (node (lf 7852466197) (lf 747674508521160716) (lf 7852466197) (lf 7852466197)) (node (lf 114852675792889672658419804) (lf 8707854103567829532742) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 85766202163224)) (node (node (lf 11142328850567594819598) (lf 860280998456541222) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241869853) (lf 909808493555908628) (lf 6241869853) (lf 6241869853)) (lf 3490079) (lf 12080021548)))) (node (node (node (node (lf 1335429) (lf 12214337590) (lf 1335429) (lf 1335429)) (node (lf 29140480991253) (lf 1004423674591936554) (lf 29140480991253) (lf 29140480991253)) (node (lf 1135028616763637916) (lf 81371645935636) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3408193)) (node (node (lf 7453250302387237781643) (lf 1008906378532012078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516143) (lf 122609640030288) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 7305739406784581795878) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359103)) (node (node (lf 48932092846089) (lf 9298140911126400680014) (lf 48932092846089) (lf 48932092846089)) (node (lf 129756131049612) (lf 7453250292487068925960) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121147447) (lf 8707773031077955321912) (lf 8121147447) (lf 8121147447)) (lf 112163273752630)) (node (node (lf 303139) (lf 1004400583371014164) (lf 303139) (lf 303139)) (node (lf 9076798001593970114710) (lf 828739305035202572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056431) (lf 1008906378532012056))) (node (node (node (lf 4630585349) (lf 14362935382) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 972882535221231672) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890961569) (lf 801730898189238308) (lf 123709890961569) (lf 123709890961569)) (lf 3244363)) (node (node (lf 1695887) (lf 8265123229802647207990) (lf 1695887) (lf 1695887)) (node (lf 56630687948871) (lf 990910671653404760) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 801734199140040746) (lf 16846250187) (lf 16846250187)) (lf 117660831105048)) (node (node (lf 12550627467) (lf 1004392885984198664) (lf 12550627467) (lf 12550627467)) (node (lf 22549241934) (lf 8707754990291166740488) (lf 22549241934) (lf 22549241934)) (node (lf 66527500640313) (lf 990900775847247940) (lf 66527500640313) (lf 66527500640313)) (lf 13691846851)) (node (node (lf 125355399856260) (lf 1004423673115541524) (lf 125355399856260) (lf 125355399856260)) (node (lf 123159866687688) (lf 1062926485658894348) (lf 123159866687688) (lf 123159866687688)) (lf 17249050873) (lf 1117010363385823256))) (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 118753631862852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 90165322743844) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 14161191059) (lf 119860459274330) (lf 14161191059) (lf 14161191059)) (node (lf 119310502125705) (lf 6051162634893771505672) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 909820590197129258) (lf 1957999) (lf 1957999)) (lf 981891931620196380)) (node (node (lf 14832345237) (lf 1004384090159480844) (lf 14832345237) (lf 14832345237)) (node (lf 5973368901) (lf 6789140486433576091660) (lf 5973368901) (lf 5973368901)) (node (lf 16980599027) (lf 118755041148996) (lf 16980599027) (lf 16980599027)) (lf 1008923975214694486)) (node (node (lf 90068884532267569981440010) (lf 891817740586237988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 138003407855819) (lf 8707628896098669903892) (lf 138003407855819) (lf 138003407855819)) (lf 3293453) (lf 1008916278163537948))) (node (node (node (lf 13490004103) (lf 123151745286188) (lf 13490004103) (lf 13490004103)) (node (lf 12550758555) (lf 1004418178912763974) (lf 12550758555) (lf 12550758555)) (node (lf 7315693605) (lf 990882084149657636) (lf 7315693605) (lf 7315693605)) (lf 3244397)) (node (node (lf 810733704834072708) (lf 1117005970976735310) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 113813212455051) (lf 6125057697579801018376) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 97864320352306) (lf 16846315731) (lf 16846315731)) (lf 14362894422)) (node (node (lf 1564827) (lf 1004421473555382284) (lf 1564827) (lf 1564827)) (node (lf 7852302357) (lf 8707610877302113878028) (lf 7852302357) (lf 7852302357)) (node (lf 16980599021) (lf 111058459689034) (lf 16980599021) (lf 16980599021)) (lf 1134992876326060056)) (node (node (lf 32439284424723) (lf 91265841004582) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057693) (lf 990873288056537108) (lf 68725987057693) (lf 68725987057693)) (lf 3309861) (lf 1638444)))) (node (node (node (node (lf 1335431) (lf 13423296570) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 860288695843356722) (lf 64325255864357) (lf 64325255864357)) (node (lf 778331) (lf 747687703466000420) (lf 778331) (lf 778331)) (lf 3547567)) (node (node (lf 9887652997285959254020) (lf 109963242897460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11806492703664705568800) (lf 972892974609006674) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 197920146923622) (lf 8707691956389057855526) (lf 197920146923622) (lf 197920146923622)) (lf 107212852920344)) (node (node (lf 84628054252200188107210760) (lf 9150566962934502342742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535523139655) (lf 8707628889501600137224) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 7969939296925250109496) (lf 16712130775) (lf 16712130775)) (lf 1135014320695902262)) (node (node (lf 1351843) (lf 122605479165972) (lf 1351843) (lf 1351843)) (node (lf 5973401625) (lf 76972793823244) (lf 5973401625) (lf 5973401625)) (lf 2023647) (lf 123151745286168))) (node (node (node (lf 2483200005) (lf 13826097230) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669491) (lf 105015709433912) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 801730900605157412) (lf 876645) (lf 876645)) (lf 3293521)) (node (node (lf 10805682313) (lf 1117004870257147962) (lf 10805682313) (lf 10805682313)) (node (lf 118211393167559) (lf 120953259155548) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 828755795293700138) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 136350381572120)) (node (node (lf 1286173) (lf 122604673859592) (lf 1286173) (lf 1286173)) (node (lf 6107619411) (lf 8707836055084459556872) (lf 6107619411) (lf 6107619411)) (node (lf 141303956054201) (lf 945866977925742660) (lf 141303956054201) (lf 141303956054201)) (lf 123158725681248)) (node (node (lf 56628540137479) (lf 1062972117538930708) (lf 56628540137479) (lf 56628540137479)) (node (lf 136354476007624) (lf 7453223277486374420500) (lf 136354476007624) (lf 136354476007624)) (lf 17249018081) (lf 1135030259721961496))) (node (node (node (lf 11208302727) (lf 4295344172) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023577) (lf 122610311200836) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1062939679261229092) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 14161240211) (lf 981897981886939214) (lf 14161240211) (lf 14161240211)) (node (lf 118760746303624) (lf 630578719186059272) (lf 118760746303624) (lf 118760746303624)) (node (lf 1958095) (lf 8707836073776157229098) (lf 1958095) (lf 1958095)) (lf 548908)) (node (node (lf 778273) (lf 1004393985764278284) (lf 778273) (lf 778273)) (node (lf 7852499027) (lf 738667310071709708) (lf 7852499027) (lf 7852499027)) (node (lf 16846315739) (lf 129750157590596) (lf 16846315739) (lf 16846315739)) (lf 1135024766928781398)) (node (node (lf 1053944578863022218) (lf 972882533879054372) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675162) (lf 7305739396888977145876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424537) (lf 1135019266753396764))) (node (node (node (lf 2885787659) (lf 113263388508204) (lf 2885787659) (lf 2885787659)) (node (lf 9224227823600260169882) (lf 108864469794886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 8117513238520078680100) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 5838675991) (lf 1117010369023246422) (lf 5838675991) (lf 5838675991)) (node (lf 120410416439435) (lf 7305649318299359805448) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867123) (lf 972878680487919672) (lf 68727597867123) (lf 68727597867123)) (lf 15033983072)) (node (node (lf 1564815) (lf 122604942589964) (lf 1564815) (lf 1564815)) (node (lf 119311441748167) (lf 765688907835981836) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 972888577971781706) (lf 1056891) (lf 1056891)) (lf 1638424)) (node (node (lf 102816619602099) (lf 105014501376038) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709890977949) (lf 891794097865015316) (lf 123709890977949) (lf 123709890977949)) (lf 3457325) (lf 14630469676))))) (node (node (node (node (node (lf 548869) (lf 12214255662) (lf 548869) (lf 548869)) (node (lf 8929061901273753084066) (lf 105014769516586) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709890863261) (lf 7969939277134040809492) (lf 123709890863261) (lf 123709890863261)) (lf 3326259)) (node (node (lf 11476770955) (lf 1008923970718318636) (lf 11476770955) (lf 11476770955)) (node (lf 12483723420) (lf 972888576562495562) (lf 12483723420) (lf 12483723420)) (node (lf 7047274535) (lf 1062939679798427684) (lf 7047274535) (lf 7047274535)) (lf 3187075)) (node (node (lf 12282159239) (lf 1135043459230433400) (lf 12282159239) (lf 12282159239)) (node (lf 8634058124478159274122) (lf 8707601867903835865096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 7453376419664914595896) (lf 68727597867061) (lf 68727597867061)) (lf 98960543219756)) (node (node (lf 6509830173) (lf 860277698713649172) (lf 6509830173) (lf 6509830173)) (node (lf 135804250415255) (lf 7305739392490930634764) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457138689183988937637950) (lf 118755041149008) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 13422133272))) (node (node (node (lf 1335443) (lf 13825065024) (lf 1335443) (lf 1335443)) (node (lf 12148170901) (lf 122607492825138) (lf 12148170901) (lf 12148170901)) (node (lf 1827031) (lf 7305676355290286866468) (lf 1827031) (lf 1827031)) (lf 3342661)) (node (node (lf 13758472325) (lf 8265123228703135580212) (lf 13758472325) (lf 13758472325)) (node (lf 614467) (lf 115455701016658) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 8707755006783841157158) (lf 7181262891) (lf 7181262891)) (lf 10939269144)) (node (node (lf 6107389979) (lf 9298276025712291807322) (lf 6107389979) (lf 6107389979)) (node (lf 1071978770998051014) (lf 7969822176946659196936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 972878682367131704) (lf 16577781943) (lf 16577781943)) (lf 981891933633462330)) (node (node (lf 10773132750418740527108) (lf 945860935041040404) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6510288921) (lf 7748542315054057996300) (lf 6510288921) (lf 6510288921)) (lf 2105473) (lf 136352864600088))) (node (node (node (lf 11074084997) (lf 16913105020) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925158) (lf 111063492804676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 7969822192339821985828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 1204243) (lf 136352864600128) (lf 1204243) (lf 1204243)) (node (lf 127007083520135) (lf 12818743400) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399468076) (lf 828755797709619242) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 878301993364799516)) (node (node (lf 121506572230805) (lf 990866691188293640) (lf 121506572230805) (lf 121506572230805)) (node (lf 133605092909203) (lf 6789068428839538032652) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315055288) (lf 115454224498756) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 123158994116704)) (node (node (lf 126455045701766) (lf 860280998322323492) (lf 126455045701766) (lf 126455045701766)) (node (lf 104576584825608357357895706) (lf 8707601874500905631764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3252619) (lf 85766202294300))) (node (node (node (lf 13355901063) (lf 112162400288812) (lf 13355901063) (lf 13355901063)) (node (lf 16644513972) (lf 129749620613188) (lf 16644513972) (lf 16644513972)) (node (lf 1876069) (lf 891802893152731172) (lf 1876069) (lf 1876069)) (lf 3178857)) (node (node (lf 1946361877) (lf 1008926176720978010) (lf 1946361877) (lf 1946361877)) (node (lf 12175328519692063694914) (lf 8707493781512778776584) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17181819116) (lf 7969822200036403380274) (lf 17181819116) (lf 17181819116)) (lf 1597504)) (node (node (lf 1319067) (lf 891789698409218060) (lf 1319067) (lf 1319067)) (node (lf 7852499033) (lf 738667312487628812) (lf 7852499033) (lf 7852499033)) (node (lf 9298289549712696230074) (lf 1062958370958999622) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1135030264486920288)) (node (node (lf 59926403915789) (lf 105014367256612) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725987057755) (lf 8707691946493453205524) (lf 68725987057755) (lf 68725987057755)) (lf 3522845) (lf 9298140883638609985564)))) (node (node (node (node (lf 1106053) (lf 13691682868) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 972882534281707562) (lf 1482805) (lf 1482805)) (node (lf 1008927827197264028) (lf 990873288862040084) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3506491)) (node (node (lf 11476885643) (lf 1117015860944044076) (lf 11476885643) (lf 11476885643)) (node (lf 532543) (lf 1062972121162809418) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 765703203097755686) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 31337759285257) (lf 9298122896727891165262) (lf 31337759285257) (lf 31337759285257)) (node (lf 130306960629901) (lf 6789167505832317108232) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566517) (lf 891813889074315320) (lf 8389566517) (lf 8389566517)) (lf 1135014320561684532)) (node (node (lf 1319069) (lf 860280997248581652) (lf 1319069) (lf 1319069)) (node (lf 8191327264458147414166) (lf 7969822179145682452492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105567) (lf 990907374527807570) (lf 2105567) (lf 2105567)) (lf 123151745138712))) (node (node (node (lf 872488965) (lf 16643981376) (lf 872488965) (lf 872488965)) (node (lf 12148056213) (lf 1004413779926663224) (lf 12148056213) (lf 12148056213)) (node (lf 106390194929471084095537184) (lf 765702103586127908) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293511)) (node (node (lf 5301985295) (lf 1008906378532094006) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 115456506216511) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 1062940778773151782) (lf 15906726059) (lf 15906726059)) (lf 13691805720)) (node (node (lf 14698127515) (lf 12818645087) (lf 14698127515) (lf 14698127515)) (node (lf 8781650092016033906830) (lf 945830694041976840) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 1062950674914705464) (lf 66528306077785) (lf 66528306077785)) (lf 13423370304)) (node (node (lf 125906229436549) (lf 1004421474092253204) (lf 125906229436549) (lf 125906229436549)) (node (lf 136904298930391) (lf 1062926485121794060) (lf 136904298930391) (lf 136904298930391)) (lf 8658034785) (lf 136353133035544))) (node (node (node (lf 738671712145571973) (lf 123159932829786) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1515577) (lf 115461539381316) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 828752499174735908) (lf 1876163) (lf 1876163)) (lf 3490139)) (node (node (lf 10134659219) (lf 981902372551442496) (lf 10134659219) (lf 10134659219)) (node (lf 8486430125394151096454) (lf 129750157590623) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 93466273546282) (lf 15906676941) (lf 15906676941)) (lf 112163273539612)) (node (node (lf 121506840682645) (lf 74774576095240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1089988771729391762) (lf 6125057699778824273932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615707) (lf 990907372917112900) (lf 8389615707) (lf 8389615707)) (lf 981897981551394894)) (node (node (lf 32438747504683) (lf 105014366863396) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003542139083) (lf 747678909788897300) (lf 138003542139083) (lf 138003542139083)) (lf 3293449) (lf 1008892084880932892))) (node (node (node (lf 1188963496369373188) (lf 113254932676652) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12550824107) (lf 14966227012) (lf 12550824107) (lf 12550824107)) (node (lf 7047258149) (lf 909817291662245924) (lf 7047258149) (lf 7047258149)) (lf 3342697)) (node (node (lf 85771907383428) (lf 1135030264822464608) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291233317385788735498) (lf 7748299118475156291592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 7453376416366379712562) (lf 7718199347) (lf 7718199347)) (lf 1671363)) (node (node (lf 1826977) (lf 1004418175020449804) (lf 1826977) (lf 1826977)) (node (lf 7852499013) (lf 7305658327697637818380) (lf 7852499013) (lf 7852499013)) (node (lf 14020102025499227619420) (lf 990900777458040902) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 109961631989784)) (node (node (lf 1466419) (lf 860285396503117862) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 81369229721620) (lf 68725718605853) (lf 68725718605853)) (lf 3178789) (lf 12214255660)))) (node (node (node (node (lf 1597573) (lf 13423263798) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 105014769811498) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135030266232406172) (lf 6789149506826970382372) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3440961)) (node (node (lf 1155085) (lf 13691846702) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 12818645072) (lf 1564859) (lf 1564859)) (node (lf 1621361843598311524) (lf 7453313359374526644262) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3383707)) (node (node (lf 84628054144109948558278664) (lf 9150593980134220103758) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1062970472097464460) (lf 765686708812726280) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986667575) (lf 972878680488017976) (lf 7986667575) (lf 7986667575)) (lf 927848737836482614)) (node (node (lf 319523) (lf 1004403881905946644) (lf 319523) (lf 319523)) (node (lf 1777753) (lf 891789696731480076) (lf 1777753) (lf 1777753)) (lf 2056415) (lf 1008908577555300376))) (node (node (node (lf 1409392645) (lf 15034024032) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 1004421476508172344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564941984) (lf 7305712384087305895972) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178833)) (node (node (lf 13892706439) (lf 112163609329722) (lf 13892706439) (lf 13892706439)) (node (lf 12027736550504854511682) (lf 118754235899992) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 828755794488393770) (lf 16846250155) (lf 16846250155)) (lf 119859854393368)) (node (node (lf 14698111115) (lf 860288693024784392) (lf 14698111115) (lf 14698111115)) (node (lf 184724396580942) (lf 8707773004689676255240) (lf 184724396580942) (lf 184724396580942)) (node (lf 113643749955258445950812216) (lf 1062958370958917700) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 117661167542358)) (node (node (lf 1026919682161262724) (lf 105013293416468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 136354476007638) (lf 6272631656766815633428) (lf 136354476007638) (lf 136354476007638)) (lf 2105597) (lf 1008926169741606936))) (node (node (node (lf 4765048839) (lf 98959536537644) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 122610042732612) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 945846087204765732) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 12013723795) (lf 123158994157664) (lf 12013723795) (lf 12013723795)) (node (lf 14497161414) (lf 6124949611188743929864) (lf 14497161414) (lf 14497161414)) (node (lf 7449731119) (lf 93465468338218) (lf 7449731119) (lf 7449731119)) (lf 1008913529384468508)) (node (node (lf 14832345229) (lf 860277698176778252) (lf 14832345229) (lf 14832345229)) (node (lf 7852466259) (lf 738667309266403340) (lf 7852466259) (lf 7852466259)) (node (lf 16980599019) (lf 120954064437316) (lf 16980599019) (lf 16980599019)) (lf 1008923977362178134)) (node (node (lf 102266058326154) (lf 909832139095752740) (lf 102266058326154) (lf 102266058326154)) (node (lf 138003407790235) (lf 801722102096216084) (lf 138003407790235) (lf 138003407790235)) (lf 3326221) (lf 1135017067730141212))) (node (node (node (lf 13490004101) (lf 136347495432236) (lf 13490004101) (lf 13490004101)) (node (lf 16845856939) (lf 972886377539240006) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 90166933454884) (lf 7852564549) (lf 7852564549)) (lf 3309933)) (node (node (lf 98966516703364) (lf 1135020369486250062) (lf 98966516703364) (lf 98966516703364)) (node (lf 129207314784459) (lf 6272631650169745866760) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 891813885987291192) (lf 16846315699) (lf 16846315699)) (lf 14631067738)) (node (node (lf 1826971) (lf 990868890211549196) (lf 1826971) (lf 1826971)) (node (lf 1761367) (lf 6789167508031340363788) (lf 1761367) (lf 1761367)) (node (lf 17249050861) (lf 7969939306820854759498) (lf 17249050861) (lf 17249050861)) (lf 360472)) (node (node (lf 92487031319406406334308386) (lf 122606687125542) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8389369885) (lf 81370840334356) (lf 8389369885) (lf 8389369885)) (lf 3326245) (lf 1671212)))) (node (node (node (node (lf 1597575) (lf 113262180548666) (lf 1597575) (lf 1597575)) (node (lf 64324987297813) (lf 105015306387506) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 747687705076613156) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 10537246859) (lf 112162266153012) (lf 10537246859) (lf 10537246859)) (node (lf 1441222253865320480) (lf 1004421478253002834) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 197920146923620) (lf 828753598686363686) (lf 197920146923620) (lf 197920146923620)) (lf 1335320)) (node (node (lf 84628054252200188107194376) (lf 9298140915524447191126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 61028331806795) (lf 6789203534629336137736) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130743) (lf 945857084602859576) (lf 16712130743) (lf 16712130743)) (lf 109964250529850)) (node (node (lf 1368227) (lf 891794096455729172) (lf 1368227) (lf 1368227)) (node (lf 66526963769431) (lf 1062926485121695756) (lf 66526963769431) (lf 66526963769431)) (lf 2023615) (lf 13691846680))) (node (node (node (lf 4630683653) (lf 14362968150) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 122607895478328) (lf 101717107859607) (lf 101717107859607)) (node (lf 876647) (lf 828752495953510436) (lf 876647) (lf 876647)) (lf 3342673)) (node (node (lf 1155209) (lf 13691846720) (lf 1155209) (lf 1155209)) (node (lf 127007486189767) (lf 1062970465587028060) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590572) (lf 7748461266753439596586) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 136352529055768)) (node (node (lf 10478164982626875818004) (lf 891817738707189768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7718232147) (lf 1062924286098735112) (lf 7718232147) (lf 7718232147)) (node (lf 140754200477912) (lf 972888576092618820) (lf 140754200477912) (lf 140754200477912)) (lf 136352865214584)) (node (node (lf 10847144907794593103878) (lf 105013293514772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1794139) (lf 738671708118220820) (lf 1794139) (lf 1794139)) (lf 2105569) (lf 10469507100))) (node (node (node (lf 13355786375) (lf 819754091852234796) (lf 13355786375) (lf 13355786375)) (node (lf 136901614297269) (lf 12818645060) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 90167738662948) (lf 1925283) (lf 1925283)) (lf 3539297)) (node (node (lf 14161436819) (lf 1008919579651211342) (lf 14161436819) (lf 14161436819)) (node (lf 118760746303624) (lf 7305541231908302716936) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943823) (lf 1062942977796407338) (lf 16040943823) (lf 16040943823)) (lf 1597486)) (node (node (lf 221207) (lf 1004396184787566604) (lf 221207) (lf 221207)) (node (lf 6241804309) (lf 7748371178268217606156) (lf 6241804309) (lf 6241804309)) (node (lf 16846315707) (lf 7748542346939895201862) (lf 16846315707) (lf 16846315707)) (lf 1008926174237950042)) (node (node (lf 1053944578863022218) (lf 972867685841567780) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029609626) (lf 7748461254658811691028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073) (lf 8043708243428550230044))) (node (node (node (lf 5033271307) (lf 117661435084844) (lf 5033271307) (lf 5033271307)) (node (lf 12550840477) (lf 1062958370959122502) (lf 12550840477) (lf 12550840477)) (node (lf 15839568036) (lf 8707836070477622345764) (lf 15839568036) (lf 15839568036)) (lf 3375481)) (node (node (lf 5838659603) (lf 1135024767532761174) (lf 5838659603) (lf 5838659603)) (node (lf 8634058124478226456770) (lf 7453223270889304653832) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121131123) (lf 990893079265837112) (lf 8121131123) (lf 8121131123)) (lf 16644333688)) (node (node (lf 1826959) (lf 1062926485121916940) (lf 1826959) (lf 1826959)) (node (lf 135804250415315) (lf 7969759128750899150860) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 990902976481296458) (lf 1056887) (lf 1056887)) (lf 1671192)) (node (node (lf 133602945179827) (lf 122606687420454) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103053766861) (lf 7748542319452104507412) (lf 139103053766861) (lf 139103053766861)) (lf 3359023) (lf 15033172012))))) (node (node (node (node (node (lf 90119) (lf 12482723886) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 93464864260138) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103322218653) (lf 8117513229723985657876) (lf 139103322218653) (lf 139103322218653)) (lf 3424567)) (node (node (lf 13624254603) (lf 1117010363385823276) (lf 13624254603) (lf 13624254603)) (node (lf 16912957620) (lf 990902975072010314) (lf 16912957620) (lf 16912957620)) (node (lf 6912794663) (lf 6789167522324991524902) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 14429642887) (lf 8043744299713359953998) (lf 14429642887) (lf 14429642887)) (node (lf 130306960629963) (lf 738665113464373256) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121131109) (lf 7969885253729721565240) (lf 8121131109) (lf 8121131109)) (lf 102259078152236)) (node (node (lf 4362346521) (lf 1004392886789505044) (lf 4362346521) (lf 4362346521)) (node (lf 118211661586583) (lf 7453313345080875483148) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 120954064437328) (lf 2105595) (lf 2105595)) (lf 13690568728))) (node (node (node (lf 1597587) (lf 14362001472) (lf 1597587) (lf 1597587)) (node (lf 12416622757) (lf 105015709040696) (lf 12416622757) (lf 12416622757)) (node (lf 1827023) (lf 7453250307880231714852) (lf 1827023) (lf 1827023)) (lf 3162439)) (node (node (lf 13758603405) (lf 837769590544482358) (lf 13758603405) (lf 13758603405)) (node (lf 680003) (lf 122609640210514) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1062940778772955174) (lf 16040960235) (lf 16040960235)) (lf 13423108120)) (node (node (lf 10537361555) (lf 9298276029010826690656) (lf 10537361555) (lf 10537361555)) (node (lf 999912930287337614) (lf 828737105206640648) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 990893080876646456) (lf 16577650871) (lf 16577650871)) (lf 1008913531397734458)) (node (node (lf 10773348923200854310916) (lf 945837291984273428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8120901657) (lf 909804097522712588) (lf 8120901657) (lf 8120901657)) (lf 8658067577) (lf 138551887888408))) (node (node (node (lf 10000375941) (lf 117661569302606) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925142) (lf 111057050353732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 8117396144929766834212) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 3422724115) (lf 138551887888448) (lf 3422724115) (lf 3422724115)) (node (lf 127008023109831) (lf 7785480287) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 891806189405896746) (lf 16980484331) (lf 16980484331)) (lf 878304192388087836)) (node (node (lf 10537361549) (lf 105012488110088) (lf 10537361549) (lf 10537361549)) (node (lf 133605361344659) (lf 666609715228344332) (lf 133605361344659) (lf 133605361344659)) (node (lf 140754200232120) (lf 129749620490308) (lf 140754200232120) (lf 140754200232120)) (lf 136353133650040)) (node (node (lf 1035927981061849222) (lf 860285396368900132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510733439179) (lf 6789149498030877360148) (lf 121510733439179) (lf 121510733439179)) (lf 3293443) (lf 112160655376412))) (node (node (node (lf 13356032135) (lf 102258876825644) (lf 13356032135) (lf 13356032135)) (node (lf 1531963) (lf 129757338239044) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 8707755005684329529380) (lf 7315726437) (lf 7315726437)) (lf 3211625)) (node (node (lf 29138736029701) (lf 1117012567778066522) (lf 29138736029701) (lf 29138736029701)) (node (lf 12175256455500754599946) (lf 6051198663690790535176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 828760194950823986) (lf 1990771) (lf 1990771)) (lf 1638563)) (node (node (lf 1319063) (lf 1004411577950584844) (lf 1319063) (lf 1319063)) (node (lf 7852466245) (lf 6272640659568023879692) (lf 7852466245) (lf 7852466245)) (node (lf 2072701) (lf 108859436433478) (lf 2072701) (lf 2072701)) (lf 1135043458626453624)) (node (node (lf 1351139264859242508) (lf 90167738884132) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53332555816989) (lf 828743703081713684) (lf 53332555816989) (lf 53332555816989)) (lf 3359007) (lf 9298167905236374257692)))) (node (node (node (node (lf 1138821) (lf 136351522422836) (lf 1138821) (lf 1138821)) (node (lf 31339638579237) (lf 990896932791222314) (lf 31339638579237) (lf 31339638579237)) (node (lf 1135030266232520860) (lf 990873289667346452) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 13624369291) (lf 100059853537326) (lf 13624369291) (lf 13624369291)) (node (lf 516155) (lf 111058459639871) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 8707628905994274553894) (lf 16577781927) (lf 16577781927)) (lf 3506557)) (node (node (lf 48929945329673) (lf 8265123242996786741326) (lf 48929945329673) (lf 48929945329673)) (node (lf 129757137707210) (lf 765686708007419912) (lf 129757137707210) (lf 129757137707210)) (node (lf 2023543) (lf 7969903268128231079992) (lf 2023543) (lf 2023543)) (lf 878304194132918326)) (node (node (lf 15100813469) (lf 1004396185324437524) (lf 15100813469) (lf 15100813469)) (node (lf 9076798002144061571222) (lf 828739304229896204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105535) (lf 115456506396754) (lf 2105535) (lf 2105535)) (lf 100059853537304))) (node (node (node (lf 1409359877) (lf 1671368) (lf 1409359877) (lf 1409359877)) (node (lf 828761849185206420) (lf 105015709139000) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 106390194929471083827036192) (lf 8707628904894762926116) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162443)) (node (node (lf 1171595) (lf 1117004869988712502) (lf 1171595) (lf 1171595)) (node (lf 1459221259480481796) (lf 115461539659858) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 6789203553321033809962) (lf 16040943819) (lf 16040943819)) (lf 113262784528408)) (node (node (lf 12550627475) (lf 630578720997998600) (lf 12550627475) (lf 12550627475)) (node (lf 184724396580942) (lf 1062924286098440200) (lf 184724396580942) (lf 184724396580942)) (node (lf 66528306077753) (lf 108857020432452) (lf 66528306077753) (lf 66528306077753)) (lf 13691805760)) (node (node (lf 98967120789636) (lf 990896931314827284) (lf 98967120789636) (lf 98967120789636)) (node (lf 136903762043081) (lf 8707836057283482812428) (lf 136903762043081) (lf 136903762043081)) (lf 8658034753) (lf 981902372551442456))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (node (lf 66524279136309) (lf 115455096930372) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 891802890871013412) (lf 1876131) (lf 1876131)) (lf 3539291)) (node (node (lf 10403094675) (lf 113263389507662) (lf 10403094675) (lf 10403094675)) (node (lf 8486466154191170060422) (lf 129757338304620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484301) (lf 891806191687614506) (lf 16980484301) (lf 16980484301)) (lf 927848736091652124)) (node (node (lf 10537312397) (lf 860268902083624972) (lf 10537312397) (lf 10537312397)) (node (lf 1089990970752647314) (lf 6272631652368769122316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 115455700910148) (lf 8389615675) (lf 8389615675)) (lf 1008919579315667022)) (node (node (lf 32438613270539) (lf 90166329376804) (lf 32438613270539) (lf 32438613270539)) (node (lf 121510733373595) (lf 6789167512429386874900) (lf 121510733373595) (lf 121510733373595)) (lf 3326217) (lf 112163609083932))) (node (node (node (lf 145136138895364) (lf 117653516058668) (lf 145136138895364) (lf 145136138895364)) (node (lf 12550824091) (lf 909835982755938374) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 8707773020082839044132) (lf 7852630117) (lf 7852630117)) (lf 3178861)) (node (node (lf 98966516703378) (lf 1135043458961997944) (lf 98966516703378) (lf 98966516703378)) (node (lf 120410416455883) (lf 8707529810309797806088) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 945853783786258482) (lf 16577880275) (lf 16577880275)) (lf 13826023502)) (node (node (lf 1269911) (lf 972882532268441612) (lf 1269911) (lf 1269911)) (node (lf 6241689621) (lf 7453232280287582666764) (lf 6241689621) (lf 6241689621)) (node (lf 14020102025499227553884) (lf 1062958370959196230) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 981870486713761816)) (node (node (lf 32439284441139) (lf 860288695038050342) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389402717) (lf 945837291111743508) (lf 8389402717) (lf 8389402717)) (lf 3195173) (lf 12482723884)))) (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 105014769909802) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 747687702660694052) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 1206980094170578948) (lf 113263120072750) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564855) (lf 7785283647) (lf 1564855) (lf 1564855)) (node (lf 197919140266084) (lf 7969822193439333613606) (lf 197919140266084) (lf 197919140266084)) (lf 3408255)) (node (node (lf 84628054252200188107210772) (lf 9298167932724164952142) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129757137707148) (lf 8117333079141820743688) (lf 129757137707148) (lf 129757137707148)) (node (lf 16712130803) (lf 101162049732664) (lf 16712130803) (lf 16712130803)) (lf 981891933365026870)) (node (node (lf 352291) (lf 105013293121556) (lf 352291) (lf 352291)) (node (lf 6510288983) (lf 909804095509397516) (lf 6510288983) (lf 6510288983)) (lf 2056383) (lf 13422297112))) (node (node (node (lf 2483134469) (lf 16644636792) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407757334) (lf 990896933730746424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564909216) (lf 7453286336677250744356) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3211601)) (node (node (lf 1171597) (lf 927851486883987514) (lf 1171597) (lf 1171597)) (node (lf 12027736546106338197510) (lf 1062968266563772504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 7305739408983605051434) (lf 15772246187) (lf 15772246187)) (lf 123156241842200)) (node (node (lf 14698373275) (lf 105012487815176) (lf 14698373275) (lf 14698373275)) (node (lf 22549364817) (lf 1062924286098538504) (lf 22549364817) (lf 22549364817)) (node (lf 113643749955258445145505848) (lf 108859436351556) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 119860190797914)) (node (node (lf 1368103) (lf 122605479460884) (lf 1368103) (lf 1368103)) (node (lf 136354006221000) (lf 738671707312914452) (lf 136354006221000) (lf 136354006221000)) (lf 17249050849) (lf 1135026961187029016))) (node (node (node (lf 9597689991) (lf 100059182383148) (lf 9597689991) (lf 9597689991)) (node (lf 35737953542169) (lf 120959097602116) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892515) (lf 990882084149559332) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 14161207443) (lf 136353133691000) (lf 14161207443) (lf 14161207443)) (node (lf 118760746303624) (lf 6272523563778688778248) (lf 118760746303624) (lf 118760746303624)) (node (lf 1958123) (lf 1062942977796210730) (lf 1958123) (lf 1958123)) (lf 1135014318951071772)) (node (node (lf 8117288054694580748428) (lf 1004392886252634124) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5973368853) (lf 7305649320498383061004) (lf 5973368853) (lf 5973368853)) (node (lf 16980599003) (lf 129749620686916) (lf 16980599003) (lf 16980599003)) (lf 1117010366271782998)) (node (node (lf 128655344099490) (lf 945860936114782244) (lf 128655344099490) (lf 128655344099490)) (node (lf 9224371956933029675210) (lf 801722104512135188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375385) (lf 981896879422521372))) (node (node (node (lf 109960357789828) (lf 13691846700) (lf 109960357789828) (lf 109960357789828)) (node (lf 16845856923) (lf 1004421477447696454) (lf 16845856923) (lf 16845856923)) (node (lf 7852564517) (lf 1062939679261327396) (lf 7852564517) (lf 7852564517)) (lf 3342701)) (node (node (lf 1237015) (lf 981902380201885782) (lf 1237015) (lf 1237015)) (node (lf 120410282221707) (lf 6789140484234552836104) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 909828284765208632) (lf 16309182643) (lf 16309182643)) (lf 14631329882)) (node (node (lf 1237135) (lf 105012756545548) (lf 1237135) (lf 1237135)) (node (lf 103367511432038939215151126) (lf 765688907030675468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980484317) (lf 8117513259410799607882) (lf 16980484317) (lf 16980484317)) (lf 12214255640)) (node (node (lf 92487031301390908245950482) (lf 1004418176765280294) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709890977997) (lf 81371645640724) (lf 123709890977997) (lf 123709890977997)) (lf 3162407) (lf 13825065004)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (node (lf 12416622771) (lf 97862910771250) (lf 12416622771) (lf 12416622771)) (node (lf 778319) (lf 8707610890496253411364) (lf 778319) (lf 778319)) (lf 3195205)) (node (node (lf 13758472331) (lf 1117002670831239220) (lf 13758472331) (lf 13758472331)) (node (lf 1597507) (lf 990907373118521426) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 945847186716393510) (lf 1925227) (lf 1925227)) (lf 1597464)) (node (node (lf 1269787) (lf 9150593984532266614870) (lf 1269787) (lf 1269787)) (node (lf 61028331806791) (lf 8707664918298619166728) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880279) (lf 8117540271112959230008) (lf 16577880279) (lf 16577880279)) (lf 112163273785402)) (node (node (lf 1400995) (lf 1004411578487455764) (lf 1400995) (lf 1400995)) (node (lf 53332287348761) (lf 891789697402585100) (lf 53332287348761) (lf 53332287348761)) (lf 1958111) (lf 117661166649368))) (node (node (node (lf 4630814725) (lf 14631403610) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669463) (lf 108864469516356) (lf 135802102669463) (lf 135802102669463)) (node (lf 942183) (lf 7305739405685070168100) (lf 942183) (lf 942183)) (lf 3162451)) (node (node (lf 1319053) (lf 113263120072768) (lf 1319053) (lf 1319053)) (node (lf 113812943986823) (lf 120959097798748) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639370194860933164) (lf 7969822195638356869162) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 138551552344088)) (node (node (lf 10478164982626875817996) (lf 945830694914506760) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438020456222074355730) (lf 1062924286635638792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140754200477880) (lf 990902974870536260) (lf 140754200477880) (lf 140754200477880)) (lf 113263389466702)) (node (node (lf 10847144912192639614982) (lf 81371645861908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51133398278219) (lf 7748371182666264117268) (lf 51133398278219) (lf 51133398278219)) (lf 3162371) (lf 13423050780))) (node (node (node (lf 11208351879) (lf 837768490630152236) (lf 11208351879) (lf 11208351879)) (node (lf 12416630964) (lf 6980100164) (lf 12416630964) (lf 12416630964)) (node (lf 1990851) (lf 7453376408669798318116) (lf 1990851) (lf 1990851)) (lf 3162467)) (node (node (lf 7748434236364146507923) (lf 981902379933450326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14497161352) (lf 630578719991365640) (lf 14497161352) (lf 14497161352)) (node (lf 16040911055) (lf 93466273841194) (lf 16040911055) (lf 16040911055)) (lf 12215148598)) (node (node (lf 778267) (lf 105012756250636) (lf 778267) (lf 778267)) (node (lf 7852417093) (lf 7969732107153134878732) (lf 7852417093) (lf 7852417093)) (node (lf 16846250203) (lf 8707773038774536716358) (lf 16846250203) (lf 16846250203)) (lf 1008926176385433690)) (node (node (lf 24741897609229) (lf 990896932388569124) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956382669815962) (lf 7969822183543728963604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389) (lf 8265069172313467502620))) (node (node (node (lf 5033517067) (lf 123158993305644) (lf 5033517067) (lf 5033517067)) (node (lf 16980074677) (lf 122608835002438) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 990882084955062308) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 5838921751) (lf 1008926176989413466) (lf 5838921751) (lf 5838921751)) (node (lf 8043708269824413548682) (lf 738665111048454152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389566579) (lf 101162049634360) (lf 8389566579) (lf 8389566579)) (lf 16644595832)) (node (node (lf 8191210140627507527822) (lf 1062972117002059788) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119311441748119) (lf 765688909446594572) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 1062960569982451786) (lf 1056863) (lf 1056863)) (lf 15033171992)) (node (node (lf 102816485367955) (lf 1062954526560845862) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733389981) (lf 909808496374530068) (lf 121510733389981) (lf 121510733389981)) (lf 3522863) (lf 16643981356))))))
set_option maxRecDepth 524288 in
private def p22206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d265c6810d169137fe5868bcf021e32fa311c6510c4506be02481ae9bfb164c2c3847b09c937ee22884530ac937e6224844b0ac919ce24886729bef0e8c2164329884202cc194429d8b520a340c5829c9be716ac14d4df1854211c415741c780f6071a6f6c5530b66168a6f5c2a9084e109416846018d0a18026f0c0b30185377e237847708e6356a237cc5b08de31726eec0dd06a108d614882349bb300cc157806d034f069c30f4d93851a364a6e9c033055d370e0ce8dd29b6f021c17f4da5884a041c014812702fd347e30885fd8d2a17f268dc16b02f6030a672c6550bc31a342f045538aaa154c23141c5833a071244fc087060119ce0ce8da48ccf021c18146598c32172e32d86588b9301240d94561852a15842e2c4d70b45170e21182950ac6168a2e0c4451be6130a280c46d0351110e243805505710b6e03782098bde069e34385ca8297052c69040eb81a203aa0a5c14b164a0b6c62281931a363494232844f089633ec22181a9041a087410a8bdf19ca0344104826d197e069c5c680eb808e053c075444382962c9467d8d1b0886343c15284650be6172431182ae85b7052c5928d1b0886343c152846508f633ec69182af0c3a187c2e085c30cbe172c68f82db0a02325c2e286731a0e120c3338df08ce71134223806705be0b3a333c44f0892111c0cb8199197e33940eb81fb03851716692844d089613a46f68dea8a03014403742db82962c9467d8d1b0886343c152846508f6348c15786210b8a19cc25084bb02962c9467d8d1b0886343c152846508f6348c157861f0b86199c30e85c10cbe150c6928dc3192e36dc00c80671bc2341c16d84831be213ec280889e9b6f1194692814b164a346c2218d0f08f6348c67d82a5055e18742e0865f0c3e170c3338dc31b6e325a6e1c195090a37c427d84989b6f113c22381c49a3f33ec692844f0896111c5198a351a3e36dc6e182070212149c1c882491ba7019c0e24dc38446347a6dbc0dd1b85347e0a58b2519f6346c2218d0f054a119423d8d23055e18742e0865f1a4a113c2238a3319ca378c0cc84eb1be2120c2428d071b4a325a2a3c5590b45150e2a385890a85346e0198cfa8c5f16d42bc444399f6110c69246278c821a542eb444386e60db41af8bdf1a3e346c0698626838f00b404c414b99f634940a5836d1a3d052e692814b003e071c3138d0e838f052c69281c709d2346c221844100f2007c232844d0896376430e85c10c5e0bac1de834e8c4f1134225835f1bb9071e6db8d2319f60a8423d8c450326052c03c801f002e3494232844d088e28d46ec861d0b8218bc32f8627171a021c0428d0f197e129422282eb05d212141de8319192e120c68382d1089e11342258447038e0d3c6e9462788ca34940a58cfb1bb2188c2e485f308f631140c98627003e113c2258df7197e06a410682151bbe33926fbc6230b9217cc23d8c45034e33ea6f0c1970332378465f4db79bee311467d814b001e349422783731b6d37de25c81a308f937d62228df38cde1a1432f414b829633ea6f8c2a5094211126f6c4e909d6346c06e8ce49bcb064c01b81e50355370e1af8d1a829734940a5804306e62f7a0a5c14b1a4a113c226802906e62f7c1af80d31a35052e227800d0296370c67d803d1b6f36dc5ef4dc38296311401b8dc28c4f11ec622803f19f51746139817e8297174465f8ded00b6325c67d814b188a017468384830546013c00c800d08ca0abc30e85c10c4e0adc18c847b1a460654692844d089237c42508d0f060a113c0d7822d1bc937c623282af0c3a170432f844509d637866f08ce49bdf19ec33945d19bda33ec0a58c4508f6348c02e8d07054611946f780bd171a01ec15786210b8a174404c4def83c6370e05e8b8c8297016c64b819500b2015c00c800d1a4a1194227844b146628d40d4820d043a08545ef8ce5041209b41378cbf02fe069c0a58dc3171937b602e8d07009e006467d85ed0b82189c24182a31a4a113422582b906ea0d7c6f5c34d1a3537a6227844903b137966f28bde9bcf17cc6cd4de586e20d8c68f83c71a35378e2938109048d3786227844b0446377e13682089bbb346c1e3834e9bb718bc342861c834f00e40cb81df08f2069a6ecc2a106e62f7c00f800f055e0db401c8d1f171a375e0a880ec9bab11dc10e81aa9ba7149c084838e9ba306140b1842d0bce1a543294dcf823614dc262c5dd0cb61a0a07ac55707b503be07a801101dd130621084368877131421d84c09b9b089c5f34dcb810a07626e1c0eb017e033e06780cd02fd17de6e185f69b6b01940144005800a000c6da4dc9884e0ca2316c6510c59371e342862e9b8b17043134dc38d0a19926e0c4a30942309a2fcc6850bf136fe31486309b7b066c6db4dbb800a000424182b69b73170c3334db7845a06ba314c5c30c5136d625082e88457066c11581ae9b67066c0d74db1976e08a461e41b3833606ca6d7c6850bed06d60cd81b49b5b121424c4dab81a603ca083c103020e00a26d4c105020200a26d3c557025a0f6a6d2c067038d368e21182ef06513686146829c8f670e941d183970f65240e3d68903073e23ea6cfc129025a0c0a6cec36d06b234726cdc193034d36663a18d9786761d026cacd951b2e00b40188b409b2f3654573803715a13656017803500762b4a6c9c18b0535) (ReplayFast.packedGroup 6 0x15c0144e5b8bb6396630a829a9caf12dc6e44e27830a0e940728e271aa5395626784e49ca7010c0784da59b6606c40078de8857f0afc1954da1831e1014722413f9b4204fc2f186188bf716dc2fd412981463692093c127025200a2713ce270239394626185d50ced393e28f85a289e313c42d14e4d89aa07a2725c04b0369392624c8e479b7217ba217c6190b9610ba722c5bd0869390e25681d69c8316ac71fcda10ade198c3094e3d839a09aa71dc5b70806178271cc29b1ba2046a71bcda9049138d62b183de9c6703fc1bc469181ca14542ef45e58bca1a425bdc1e516f53846092855104d52df65be81e519b5383e02d81c49bef11ec0d84df3825a0f726ecc17101850f162a683c49ba704dc2b183dc8c2f039409e45fb880e374a0f3cda103ce17ec30b4dd58b623682672cce5027d17860c884348bb304f42f085d89ba7063c21a4dd18bba18626e5c155086932a626a81ea98af15341e145858cc616125dfc6630ca91e0605381568ca7197c3294059811202446e4405780ae01640bf47778016179a34cc4db06551a5e26d84e48d2b01146d9469387e610b22b8c6630ae11a360ce8e108bbf0fac2ef468b88323742343c51118ad1a161508dd886af2fc41ab46818b5a37da33dc4231c1d171620d8bbe8aab15542e2467999521bfa32dc7770f0119461468df28c9b0a846e941c783c6071a30dc03b1ba914060c985008527067c6e541a5832606920f4c29303d1074e0cb81d285db0a9417642b585460ad215cc2a3057108de1488236837f06540df41bd832a06f20f5c29303d50ba615282e88353064c0d441ab832606aa0fcc19903f107d60cc81f485370a3414d4299851a0a62157c2a1055d0ade15182b6867f0a9c19f43c588360f122ffc61b0bfd058e32d81628bc7196c2f1460f8cb619322eec65b0bb917d630785f48bab183c2ea45cf8c1e173a302c60f0c09002e328800a8c77194431d45d38ca2174a2fdc6790bf5191634086448cc71a34345464b8d1a192a305c68d0c15197e34a865e8b8f1a542e346498d2a1922320c6950c81182634a86088c7319ec31c46338cf618ca31bc6870c6d111634284448b7f1a142df463f8d0a18fa2c2c6970b09198634c85848cbf1a4c2c244458cbe11122f5c6630889179e330844482c717ac0b145c78bce058a005c5c7001516fe2df800a9c630c5c1814269851e09a2135c28f04d50f0e20d83c286ef10741bb4379883a0de2173c2a505cd0bae15282ea85cb0a94172442d883210b2215c419085538960cf8e249c3f108c70f4c9f8316327a07ac42301e910de21084369c1b0ab470641af833606ba717c5b11b2536de1558db69bbb13dc6ee46678556199a6f2c4731bc9227e155889e88870a8c2214da78802369a115c04b045506c60cd81b0865b109c19641d5833e07520ecc19f03b1075e0cf81d687af108c1eb430585560c1217fc2ab05fd0bf615582fc864f109c1934325884e0c92195c4270655091614b824484930a5c124424b852e092a1a4c2ad069109ee14a827a838706740e141c9833a0722101c1a10405081e0d0820686a30ab41a8434b855a0d2a0e0c19d03810b3e15482ce872710941c94391884a0e421c7c425071d090e14b8242848f0a5c123420b8342082a102c1a1040907760cf81dc85a30aa416842cd85520b32164c2a905910b2e15482ca86030aac180430385560c0a1a7c2ad069d0e2e212838a871b10941c64da389b6368a1efc42307bd0f6e21183da87b3108c1ec43dd88460f726cfc2ab1b3d10d6210843480cf0aa40334e2d88f6172263dc2ad18f5076e0cf81da9bc70a5c6f14e2b82a603ba714c1171c4f195c2edc6810bb52f362488dc28bd317a40b146478cb6191a303c6810c0d2f265e48bcc9c4b02240ec4e23891e14fa710c4c70996118a70fc13501e9019e033849105a1387600a844d0365352e22a801d0389327e20c85b1085930162d883a507e203946a98ce51c312fc65f8835506d60d9c5f74bf1980a0d8c1af8bf0980b30141b98d4a979720843bd825110290d36156834c97932f245e58373193d2f261b1835f1791386e1f88c549c33060c090813c9a9f0dcc1b18d4e9c1f04d4057817e98af16b420e8bbf0676192432586950d1a194c3218c571bed177e090841d177e0cec324864b0d2a1a342ef8643027a315e0ac83768cbb16b41d183f11aa6061432e813d0bcb186c2f24c558316383a5dfc1250aa20cec1e1435d977e31545db835d18ad10be20c842e8f630e9c1d183990f61385e26c84d708c5385632b867f8d0219fa6a9c419030a0fc421647779aa61de412987769aa7096c12a881299531a7c12d86e499471b9470786fa86af2fdc6a983571aa1205e6078d5506c236321a6c4f706991e0640b8780979b2f3465483611945384e4e08ab106c229b21a6c0dd069938462da85c51116118a707c4190b6210b432c8da0902f20b412888169c1b034c1a74e0b884a10841da4c7b884610941a4488b891e122c2d141f7833207da443c8870676222a5e0c2ad01a60d325dfcc7b177e0d645e04c7b86de0d8463d45c58b6a1712704c2ad0699381e23d81b29c0b120c029849900e2380e33585cd8ca21732700c04300ed34de69b8d43063635220edc4b70122076a5a4c46b093110de2de843682270e841cf88ea821f2d24089810f1689)) (q (ReplayFast.packedGroup 6 0xa224acc94b13ae2564141824d045e270e023897781a603b24acc94b13ae251e14a894713be0554142494786de2614023894692970d7c4f24947829e36aa130c261116e27941308eaf116e27341af89d6917f3acc4ef48b7844627b22f7c22113d909862f788b704c222fc7578aa306c62b1245fceaf117d17be45b8eaf0bde293249ec21d14d122de14b8295116d24de225845909a1236e0238dd684c30a5414b8261116f0894068426184c23abc45b88bf934a0d7c4de48b784c20dcc7578361155d098614a829704c208340688a69043a265a130ceaf149a0a5414b826101a217be5348363132d11fe185895884c30984280803b04d708944cb426192be098405e893684c317cc2e6820300a200c4037420583ca366a101c47f04c209ac23f820508da068c13082030a0217cc2f786231b7222dc1578ec0916f11fc102846d04c2270c4e289d3147d225e0378e03092d0cb64af81df140909ae01f89c6840b098474c8261138629ec23f81a3040a165c14a85a102f6163c0b58173128e00c44bb8a45127a2b0c186830b0406297421a83dd065a2a2454a82d913a60c6c44b88db117e22dc46e8625031617d413581aa927b11fc130894b03c224f24a5c947148a29744e986211bde252c25f4977948a25dc50d847f04c2077c49ec93d1429291623f81a30435286e23f89470062068c1308a1b040606aa50dc5f30c4629744e9c47f00620aba4a5c4a30942285475d8a8888ff252c23f4931863600146df8dba88ff274c23f893113992716241849688ff11fc4a589cc88ff098423f89c513c511fe23f894b938a098223fc261052e070c23f846b055e187c6dc84950a56252a498c03f006624c24f8c07b00fa281475d8a44840b09844e282048bcf18b42f349c5852e39f44e249d588a213424e2c2970382262600681b2927b0a5414b82b983ae26240ea4205840a086e10d846d08d6273210dca5d08f2278a102c261040a3a644e18a7b02f60a5c0e081c3002e114434c8301152a0b64544831b119d083e0a98288840b098415c8203041e0984102852b052e070c23f821b14d1081629582971d32070c102847f043624dc50e8e491205086e01f81a90bde36e45a4420f84c20ae410189c513aa00fc0d485f30c46193410182b91d32270c14b893d0436098c10749ef850602a24eac26113aa271c0d449d58bde36e413089c3147e120c24c82970a5e098c51349c5938a29a24e9ce9904c1271e0188ec0938b098415c803f04063ae2262c4c5022d0ae615c89cc92970a5c32d826313950ae64e189d313c60a5c74c89310382070c10280170032114422989c7052a07744e2819900a6120c150864d0c3a371415b82b906320dd41808e0913aa275c25289f0843700fc76481a8841f252c297893480e300ec086807084070834101820f138e086c4f789ca843708444f2420f841a086c50d820f13de28ea50dc2031445086e1068203042a086c4f78a1a9d9317bc6dc8e9c840b0a5414b820503813b1e01f8eb99d7206a2102c0190416114c0e14203852a0a5c10282031d8b114c00c81c89d8701ec04c4ec19d3224da75fc5f51b353aee14a81da8c8f191c3304e7d888e070a481c031042a140247cc4a308891ea648188f91cfa1ea2500c4a505d1240e1ba8903073a0e843d549f988da392428049f189da1112005c00b0be5270e14b86729313114400b81c892b312ac333426193e209844fc836d140109864c489c304c208344ac8ebb13e13af602e80769d7711e401f81ab1d7317cc75bc623055d0ad624182b493ff0f1c33349fb86f6017416749eb80fe129417549599312270c14a89fb13d607840ef89ff12b23ad62bb8eb382aa0a224fdc98913863a8475389fa9d630a0c3e24eaf852a0a5c756c0dd09ee082a750c2951d413aae0eb81d50892003c0d9498984c208b44c48a0106e627c2754ce2d09c93a9e14a8e429d4b053c1424ea3852a0a1a750c08503a93a7e241805305713a762418b489d370dec5e049fb93fe07944ac426193e228041308373131127b614a8297040a080c2258011036909865008295052e03441308e9b13d927be14b825e84c3280414b89fb1d3a203c130852f13dd3a762c782970b3a097c29f4e9b8422097c4f74e99852e3a5e02d81c09d0f0e847434e95851e153c32f4e9388a60b3427ac345072513c627a84f09d2316f42f04209832210da038c071041206a26dac17f1cf636d2747c1370ac60f6a737c5a91cdd3a3605780b1005109a6090854f04d13a2e292824a9d1306442604e8781f614441bb4e859cf600a2672cce5085908de12a80f90a2608da298ce851a5214c46c84e858a5a14cc69641138f46044c47047a587461e92741c10907251dce1f2877291c7062408d479f9d02238c1d4879e9d030e741cf87a49cff144429a4e7d8752240a73dc0db01ae05fa15fc295025605fa05ac0b509b60afa72bc3ef074a3152708c1d909ba395a6eac1cd1c211546085817e84d707342a881251baa09ac30586129cf3021473bc4ad03b107a668f81e89ceb062c6ea460d8c1a04f2738c3ef031239c2068c0d1040539ce08483909ce30e94737c42d1cdb2efc2b64e6b855a0aac1ec4e6985de161c2c583dd1ccf05c46e4460d8bc618322f2c5e50ad939960b883dc9cc71264730cdb90c3d39160c78e449cbf033c0784e5d8086) (q (ReplayFast.packedGroup 6 0x72412e83b4945b120c2428a2d06e636da516c483090a262c5618a1306be36da50cc6211bde12ea509c425084e27dc0338a729417163421084250b3614fc1da49d38136249a4ddc14f1c99262e1028987136e266c236898b007e267e50b82ae92b701242e9420592b608142cf858d133e0c34272499f8842108c6cd499592b608142108423131f05442f8830d0819256e04d895a930b3714221495b8be2249e4ad896291f3065c23388f8924b053c14542059b7a0812443c20704f5170612b85699cb6045a102c9b3040a26ec4e085690b2a16342bc85c107c6026c4a980490ba627044db858d0b36108c4ca853f0a5e24922e0c09b12a601242e085d3844e36ca2e0c9c1136e1634210859b132a14fc2978926840b026c53d8e2d12a5026e21184270136174c10284ab060a003c2e08e490846109c255830500f226dc6eb8e830c4a175404b813b0846109c25583050be7007c00780ec8b83381c4c34205813626dc2f985c1110e364c4c78467133600e41024887933e17064db85f3013617045618d93110e274c50989851415284e6c984e9130a28624e9cac314a213a453648879586119c6c988871412379c528819703c6128c15389d2910f364c44389858072119c102c2af0946078c03d80390409221e50c8ac306be282a2e0cd930b82284c5048ac306b2282a2e0c9b71586170453689b7158617045608359156117062e0836d06be2a822e0c4a303c6065c2338a511bce296c153856909d217022f9caab1375174e2e985f18b3e163427245d3806e26dc236809b1b26108c21384ab060a01e42e981df131e282415786250baa17c409d80968be326dc2368d9314120abc31285f50846109c2558305003e003c72580f28ba700dc4db846d0be2189415785d28be300dc4db846d1d7d174e211809b084e12ac182801f00f2003c4db899b0be2174c2f98dab041a03c22f8c0370131130e18d8a60840b108421184c2813736b46fa8aaf159e2a3444384a100fa39f44db8467013608146d68df5155e2b3c5a488871cfa2a344db8467130a19d431182af13a1026e21084230be617c42e9809a910f2b0c541888701df054c11480ee910f2a444db858d084a166c2118a2d0a7e14bc4434b499b7a37d2261c6250c42175404dcdef0136130c09d8b48951b2a3401c8a66951b2a344db807d013217543128a671d0711ac1574acf955e37d47418aab95862aac567835f14cd3a0e6fa81e51d0636f60258dbc9d072b0c4e889d906be27a273ec037007200ac6de89d0955f37d45578dac9c9b08a41454aaf8842108c5574e4b841a1402724c02b0072381c4e84e3f895a077270ac7f10cb3062c2d8829b0cb2327a6fac99b136e11ac01c82af0c3e36e44c584990a5627042968e0b135936b66d6899f936627041b6899a9317109421384850906262c033899e947b28f4297852d146928f655c8533147936b66d68df5158638541b68ab09c2b36b41ac8df489ab109421384d49beb2b0c536835b14a1379e2128427090a120c6ecc9f500ce290a6ebca7b13a136fe5618a509b77016c03b4db7884a109c501806714fd36b65608ac315420d7c52d4dab88da06ae01b81aa948b0c1c5224ac9861236da530c055090e0ada4dbc9b714c12a9e2128423069631ec00c84531bd526de564837306be2a9c4db4d9b82aa10324eac44713a9364e2118427012212dc1824b498ace103a553cac3154d1ede2128423157d1dbe3b78b490f6a0fcc3db4b4987ce0fb43dd497b815a393226ac2d312cd07a62d88d93015a13540f4495b92b625cc4bd8acb86a62b0c4b64ac585aa01da4bdc95b12e60da44a9495b92b625ea561c4250846034c1a54abf855a3772557c57702a6103a551c47b152b089c0d84a89808a381a4adca8908d60abc30f8db912b614ac7054a89807e00f44ab895314f711ec52ec22d1c9529162118427147f12ac17e4a238842108c2bb840a92cf0174165495b88d610942138e9d12ce019c6d6895a943716ac2a68e3e8ee710641f785030d02385429a476f8ede1dcc3b845458b7215122a3c5b50a8d285e730849693ff05946ec49ed83be2c6a4f2c5d31bcd275e2cc84e493a737d425f49c78aee26ba4dec3b1086d26d62ab83d6935f12b426849a589560c024d0c00f03b126361dd898d0b72168a4c8c12d07bd26361dd851b0765261625084be837b121402881bc930301f425082e8929f120c02982b69297149c741494785920b4402e82de917f0f1c70644bd852a3ad20e8c947132e22fc4af81d114d23a84502837114ae05541b88a57052a0a242bb8a6303c21fa20e8c261143a257c7508a05018e22fc109803b052a29a423b84eb06e206a452b85ed0be205543008def051207e42b38577039a074425e8a62928f22fc1308947129e0dcc4c04947928e26441b98a22928f251c4a58985136904fe0c185af027d26161b98ac49297080c242894b12b226bc4de8479007e0a84101819509d608541af81a9134a17b4222849f094a18144d0495986da26f24a5c21306de0dcc4a58155157d252e23c803f035217c46f7894a92ab060c09f494b852a0a242b38abf0aee2b2c0f084a30979251e750898d06e6285a302c30913fd17ae0fc86050bd522fe13089cd117e272c4aa894b13ae251c114898506e6279245fc95512b20a544e3898506de22fa4e3c295029e) (ReplayFast.packedGroup 6 0x4844aa479b84aa3b0232ec1210cb910b6072842c8ed71dac3cd48998b42167c3ecce7b069515a607285688f5b1eb43ec88af1176220444c80e504a207345e74f238316061c3d14ee98316061c35b49e58b42167c4f24bf3830e060c3b648eb980e0d7c5f947a58f4a23ac3d1479184a6096c3c84dd5876a194420647958b16166429f478d8f1a1e243da8dd50f29386604f80a51b5105660ef8158885b16bc216825b1dd11dc60b38177018510b62e585e3085a1e5470c877085af0aa416b4f218ed6061c0c187709e3f184c1054f17872a3c5a78ec50307460fbc7374f1b83fa378a78cc055037d185e1fa86168d27169c1d486929e2f1f340894f158c2600a2789c0dd069d3c46207830e82cb059421a48eb874e23aa328c5930b321942309c5a10b3e03543094f0f89120b42786c0b3064d01a605880688ed7062c0c281890ed53b2e6cd81128f3f122416441138f3e044a3e6ced11d951e6e3cd81810f993c2e23881a69d0b16842cf859900d20e4c1568e849e1312bc1804f07810602040bf45d18b42167c77a8e250ba13c1625881d89e0702340bf4141828202a2780c00d002e02a2475c3a511d53bfe26b827f03ad137e26d85a10b3e166470b8107181a137a778c2551de13bf61fc8e908f67153c3d94efb8b5e3be612d8ef29def005c1664e8f855a3a3c3b04ef58962075a779c0e507d63ba2262c4c50a6d3bc62d38181074e03942818ec08b0b15342c2415d9aa6057432ec0e50cb908d607c851304693bbe0fe8ee49ddb14343d94eeb87de196276dc5a70a063b6a774c1811dd20a6a2b4c1870b5e03e42b44ee98c2a18642ed85e302793b0607c85131d813b9e20484cf14153b262d085930b3e166470b868d033e06847644ee5848e091408281c49dc3164c2cc82011d933b84125478b9d921e2c1d2888c9dc70ec47444ee182de09ea3b9c1890ee53b7e0ce81a104893b762588292827b04f408b4edb9d2a153c306c6890ad9137e746817e84d30fd413481210c19137626f84dc9db3169c28185349daf16842cf80cf01d93b5609b82889da7011c0764ed1855a0aa41c54ecf83420ab427b84629d9b07f41234d53874a06240728e291aa53b2e08383909d930e9c1d187889d8b0fbc44149059c120f7a451c9050a16228a328c3df02de0e4a2b8c5a7030e15c43284ec381f638e2305c50d101d17a630585e88ca3096c328442f84b610ba6f9c1890ee6140c2c087b2880310046f94ec1898a14d275fc26d03ad10de1d584369b8707ec6f14c3b8212092a5e1ce0f1b860b6207fc0ff06ed177e28980e50bbd247e48f8bc31906085c10e8c3a8b5316a41f7842c8c4f189c08d4eb99ba21d8a1bcc51106f12f0e48f8bc29d6f0fe41ee4e0380a6380c4e24eb5819e042a759c51304aa14da309c0d902fd15c62b886129d5f00fc01b8b9c9d3b04241244e93806200dc5724e7d806200fc5874d419b4e3502260c1670981279673d834e82b300dc4f28ec2823b187c6d34119823a056408c413d82ba04f2739c5af1c7139c61ba810a9c73061c71c4e69844e1a5272dc3fd0af12fd609b827a837b12140de85f7092d1e961d287a4846b176c303867f046a045c10b8534951b2fd45468c129c970764724c00f002e01da717c083028e02a20eec27303b910be0c383a90b6210bc7174e039c0601ba6face7b06a1069e019806f034e19326f5c309113d379e02e82cc9bbb031c4e4467d8cbe19f429a4dcb80720aba3b9c5a70ee5086623384be80e3086403847b38b5239c20c7c18f1b951a1e1ce86868d67061435947b18f621eca2a3c2950a8d376623389c48d0310643404da788f2376227ac51f09e9186e0c9861a932b03844ca469981661a624fec4231b4d06d60da89fc9bb300fc1574dd7850e36f6145812b04f536de235864c9b5b0f1c18140f38096054c11680f29b5701741698e009b37149c739477387461dca11ac513046933ce2cc859309f2385a1edc55b07b531ee03282ca87b704b41a083ff07b5303600c81031d252f5e257830496930ffc1a74acf89120b32557c06102fd2aae0c680b102fd2a361b6837318192a0e12e81c2923f247c679821d17ad247e10a821318251ee621380b302fd1d8e0c381168d670f9c21646b18d621acc23147578eae0e7c3b147b38f661ee43d9839b123d137626e846294c30fdc1778e69086a05940b483dd0b263722505c58b0b2615e2501c5b30a7927de0c680a71bc127d61b5836914d9272627581f692bb087410b89c88c07364c0f0895c836b06d44c58ac313ee2a3450141b5884a108c0da89f514da0d8c528834b18f6006422981c4836b06d401d846d01c2109421183731c26280c1568ddd069631ec51280c50032114c27382130c0607dc11881c88c073adc30141b5950606d44e8837313d106d60708421084a108c5058a6106e60da47098a0315720d2c0da8c7a94c31084212842313ea29b4528836b069631ec52a81b580220064229844b14c206d2505c179084a166c2118a0b13ea29441568ddd069631ec1238ec494170dcc1b48a0b15712a0e1b0836314d9284e70384e480cf2a0c4c58425084e2b0c5098aab00ce36dc1af8a429557262c5618a131b6e2a361af89f4950710942138a8314260d846ec4a83884a108c1a58c7b1b6e006422983731bd6290a539c045036528b65168de694c3)))) (q (q (ReplayFast.packedGroup 6 0x15e413f83e1079638ec21643cb89ae02ec2c5859309c215e40558075017203041418ed7045e11f426c8ecf1dfe136c30981a107c209fc03980bd15da0b4c1ca879500d60f2c457845f0052154417e83f9085915462cc809302de0e4c1ca8567076a137c2148b7d108e30ac6ef8337097618dc33843cb89b2135c2cc83ca89bf22043e3878710d615a443243cb9dbe091412481fd01ee118c35687471ce61cba05dc59909be02ec50180ab07961d4c724825d09c209fc1418a0b0b42167c360819107f20eb405c813900ae15423a9c011003201da360c0ab079639242708a0b09b60ecc36083fd17ae0c4a360c0ab0796392426d8f090f3213841138a0b09b2379c2068651055a0d0435bc47d1c2d02ee05583cb1c92138413f8283141616842cf804101761adc03b83fd1059137e05884de8d7731940f08cce89bf138477f8a0b07c2089c1e580ab0c12136c126806b0b323ccc779872d041203dc08984de8d6f02ac0208e4913dd0f2e1e5820909c2282c1f08eff044e02ac30484db049a01ac2cc80b114063bcc39680f70f62137a345c68b0eae1aea345c68b0d6e0e843a9468b87520e7435844df84fe04f436084df10e63ac4433885b10da16b4147868a8d83223432c887489bf19647398788879702ac27080c10172089c23e839514160f84039858b0506087c26f8ee3075e09741e58b390d8233ca26fc0ab072a1824126806b1de603dc26f8e3b0f39211e5bd884f175a077c63b482d803204e402b481f8f6204f240ec81d03ca078c611481d96ee07845aa4813895e0bf23dfcc811e4e2ec23cec843104639cc3be43cb8b42167c73d8899079615421a1c40d076a3c2401483431ba91e66009801b00ed1e3602e8ace8d230d5c5f8836906a6302232ec11b1ba20a62307c4890646379a304c05b15d9178e23c8ec68bbf363c1b08c1289bf087c2cc8cda816302f405540a9810e0c2c05440ab8156082427080b114160f842cc8a030f4a30a209ecb5f175d02c616f80ab89be166409e80ab0f2a177c0c885fb1c763a441fc80c30ee202c45768249072a058e32d879c815704f426f84e109b6177c0c885fb1c761dc4061827f015602c45768a0b07f20f84126865d04c60eb43df81631041177e09e839509c2282c1f08c28827b0a0c2cc84df027a1e543b8839509b6178c0c88e3b1d2210dc1fc80c304fe0f8405580b115da09243e0865b02c6204c41687791032209c2ef882882c7207c146818305321864307881d083e211c0b145e389c20e542f18a0b07c209fc3ca865b0859178e2cc84d91786092209ec4e1072a162c1268a0b07c209fc3cc82631dc60ebc141876b0f7a23241fe813d10261de440c88270d2220a209ecc550532185430c86110bb6178c304878d01ca04f2464c82318aa21023ccc4df0ee213645e1865c82bb23242d6815d0f31213e5bd8cd68cbb1664742442d8f7a1dac32e8c550532213c3bf842d0c3119763bc88191056197441647bd8f8619643de484983223782423c77d01f620f240fc1230242207a40ec849103a1714423448b8916070a345c121015a1a2a40ac821106e094c40a4cdb84c630ec1da4c2b8942128c65c4c299042315441a4b7b985207845bd4c2996b6078c614479190861e444114b7d98962e440ef8cc295a7336c5694b5f96fa30ac0f18b5e99b7078c0f28af4975f336c5d781df18f93cd63ca83ba9e67166439683b6940301fc5004f318fe219643fe4f2f82120ed2796cb6903be321a792cbc91e4a0d72795c0550eed3bce2cc82631d0b087c1254c0585520b6245dc69d0de20e7c37c44df89be138405b80bf11752f9e3be884304b6208a45dc5930b320b6415482df09b22f0c26d858b050615e413f88bb1e1e10dc1bd8383075e1cb4124865b17ce17241168465180a1cac0d38ca380a22f22602ccf91a060d8c5ec4be7850611f46028a8319e608945eecbd917ce0d7c5ee4b3999461bec598c18b0dc92cb6238846b190111ce236847308f2355a578c03f13f12bb624581c495d712144fc4a8395060dcc1b08d1c9507340c1b18cf8917716842cf801700320194780817f07fa04e2457c26311751e7e64d81e1190d1cae3958aeb15da0d7c578472b8e560dcc1b08b388e572cc41b18b2c8d930cec0728c008d4f1b2439c83a50d4d1b2e125826289bf162c2cc882f1c76136426f82230b92089c772853f07763a1226fc0b7017e13844178e3b014e164c2cc827f09b2135c052809f0b161e7c3ca8a030af22a0c23e839507fa0ecc26f86cb0e561b24231479f89c2164c2c58579105e029c13f8095115d137e26d82a90f3e2b3c00d80190272137a742c7a50cb6052a457c3e1115d1a362d085930b3e16646a5868c915f20dc41087bf115e206a602c6f90dfa0e8c360c6f90dc6386c36047cf8ffa31543f8479d91a6235c3e788bd0f3a16bc779472d84c6087c61d472b88c2041c74246cb8e3a1aa439d872d180a1b2a364c7390e56386c3644ad395ae07845694f2988d23212793c1df19b927b657289ed16093c9602881a896fb07845be454188da06a216dc58b0b3215020d4c03105b606a278ac1a11e293c8601c80989e2713dc7894f1f88e606a2728c0350133128c0f1807b1ca202626efc4711bbd307660e81e119193b0658681e115ed2f3e65a81e1187922ee78f822e8ed73c843b548af8b5e) (q (ReplayFast.packedGroup 6 0x18fc6e288cb0896112420d841d14be11f415a8a41117e294c3078939038e281c0488dad149e13a419f8363018a03cc4cc460f85a62354307843109c922fe1b58355133222fc52748cb901e297c40788cb0ec525e61ad8371149e3a6c4cc4767808e1d9a465ca5911960d9452948cb94b2232c1ad8a4e8c5318a415a8a409197112c52c841f08320dc44cc8e9b1482223646582b490cb107c20c835b065e293c31a8dc5056a29041b8836513323a6c529480f8ec62194446880f007a0db422589b112de0d9c31a8ab31b8a0ad453c835f1d362a7a407c465101e0aba4b7c41f08320cba4a8cda706da278216dc21d05b521b620f841910d925361b68ab2911b119420f8419111a21b601c886c911b1d8c1af888c91b718ac6e286330c3a0b9c00182ae911b1d8c43288db129a0ad41b9888c929b107c20c88cb8c5618e4197488d883e1064197844b0892119420f841b0c6a18dc6e3861f1b6e0abc00182e7119622344a68a811d3629ba4a6c4490c0a29c46d5893e91b7112c20f8419065e18d46e282b506e60d9c1af88c8915f10044d147c7883e106c3e3486590ca22ba465c9a30c0a269a464c96b12a2259474d8970915f25242328677883e106433b864c91330aec1d582d4911b0d9c1b68ab3153622fc5424875818e08cc4e4486588ca107c20c886510db19dc1574867957a25f454586051551219601c80bd12f1216e10e8f1e90a713a420d841d067e031406488db1331213e1b6837314f210044ce40818102021c6e447638ec629aa416c41f083a20bc41d82bb10791ef620f841b09420b9215ac41f083a0ad23b1c763137e00f43de880f883e106433b47c780fa0b9a3dec2af08d62b1a3d6c04500ed1d8e3b18a6a8f57034c0144767829e02a23b1c76313ce1a1e20f84190d0d1d8e3b1894d0ece02f44c1479d8c6e0cba3b3c0390096107c20c83310c6e187c6f88e0715991d8e20f8419066218dc30f8db7158d1d5e25082ea8e8f00b4037405989b6016473b472f852e14742d1470d8a3614fa10bc217043a08545ea43918a460e4210bcbb7042e30ca360c60b0ece142c386460b8a06182a277c4f309de168a35bc51f0b4613cc1c946879b4e19de19786758c721882333c55904f515ae2a683e90ad5184e0568ca88bd728d4519817e8a6f146428b84628a6b14441d08536853703ec28885af053618542ed86450cfe1d8c74383630a690de607d83a106f115562d9857882b316d426d8e5502b1154e5a0821716a1056605985530d32056402e80b509b637242da84e5098e367c700818d0aee055a2a9c0bd02b302d405984db1b921a6421385b5031a030c4fb80a30aa6284c21384db02b2025430945538b3a12342a98d9f0cce05fc2f589fc8aa716d425584e4816b136c2da80b509c905662da85550b46155c33340b58d320af415d80b50552136c0598dc9084e17ec0c684cf098e132c0ac83950cea118c33b8a030f5105662da84db031a132c26384cf0d320af415d80b5055202cc6e484270cea118c2a9815901860274051847f00520d1c4fe4159831a02f454482d30cee168c75d89db043628340ac896e8cef367c2ce84ef0a4205fc4fe810b003e0c0a33ac4db0d32133c0598dc9098e0aec010830313fa11840128e088c27053c0e845eb870e019416745df89560c122cfc48d0b451436285850c89eb13d46a78a8c8a1b203c28688528ad30fa419d8d8c89eb177c6ac44df8b2611e62c384e48017002c0d2442d87c61a1a206c479165910060a889c28797155c75b43698a423b321a1c51f18190b6e0188500835716ec77141998aae10020b1c5271d3902ee08184f481630aa46da40ab833217aa04cc0ab02ba02c427080991c920c5c18983fd09b62f5a04cc1630b163a240ae80b10176058c16d84e117ce1e942b38d21171a33ec69184670072026477f8cbe82c706ac2c580ab0bc20fe40ae8e3b0506030405c80bb1c921d4c3ca827f076e0e542d0859f027205fc08481628357057405d8f3482bb02ac05d87950356196c039859902ba088c576824482bb02ec05587950356196c33c815d09c201cc2cc834315da3a721a1c5991dbe0b5423e8489128e3bbc26e41ab82ba138405580bb00ea02c40d58567045a06cc2328449029609fc2b481d707960d0c1b4861f0c4236e46f784bb087a128c24a852d19890da66f8836900722d120d5c4e1017602c42b3820d081a3bfc1e58467035610ec25d881d0946178c61041ab8cea19dc31185f5085a2f3c5c181ab1879103662585e31a01057627080ab01761e54039859915da057432d86791dbe09140fe82230d6d0f2e67f84710819057627080ab017a02ec03980c115da02e4169879500ea159c1e58a0b045a06cc232844b04fe057471d831307fa0ed40ed89e506ea15a41a184df17160d845a244df807237c404c861d196e2614643440d971e33047908cfe82bb13840558075079606cc13f82830892119405d8073017a030457685990446091470e822d1416066c169879500d605721a1cb83196a39445ec415d9dea136c1ca856709be057421483f905fa15a461584bb0cea18ec19b8b8903c632ea0aecef507c20e542d0840d06861ef433d80f70c26057446546138f5a196473987aa8ad32f9469683731a0115460f28c20885b0abc6d3803916a50f2e270839501761e542c9858b0506) (ReplayFast.packedGroup 6 0x5762cc83230725034e062841f08361064219890f02d20dec195876301a60ebc47240d38836106421989210776140c285892302ba2292045c0c500c21d8c20f841b082e1064069837f02be0c1448782fd001e022c202837312ee24a40bf415f81a60dec0af817b0b420caa0afc0c501a63c4c1bf806107c20e543b1841b082e056c0b0841902fe022c6d682e106e623941d787b51242140c49184090fc6057c08b824d04aa378c459415f82be056c2ec42e188360ad61d583ad0806071e474850311cd034e0018aa506be1d8a062c763000605641e380d280c31d8c03082f505f203120acc00314bd031620f841911e20fe41d688f50a0623ca030c763018a12bc2598060818b107c20d841905e2243c1d684031222140c489406180061d8c20b80c5086224b403040d386be2a92062c41b083223fa030c5a306fa0106552835f14bd000e15a815901a61d8c0018041083610740e389610f7a291c4b786350c7e018452784e9067e05541b180c51da62662030c37b00c1071e3b180030082107c20c81c70ce2291a0e3c15901a61d8c001804108d2107c20c832f087618f44e785d5130624e40e38a0705b712dc4c242b58ec6000c0208a590ec6000c020835b149e056406980f3083e1064432832f08a613dc31e8329143e17d449c8903139e0dc452e899882b31d8c00180411482107c20c888c81a71d8c001804108d2034c5208483056a18b433584950a5a294a069c763000601040698a5306aa293a069c76300060104234841f0832056429687bd065e18ec3358495090a0dac1b28a4714b226644f988bf078e38ac069867301de3c6c1a541598ec6000c5298041897211a44b786870f7a0d9c31a86371b8a187c15a83731be219341b6835f005600e40ac82db0556021c02089dd14ea26ac4a082e1153501061af836d0c9a106402082e5153e24fc184860e85cb021c155836d0c9a0dcc1bd806112a226c44a282e18336034c02e802880c3106c20e8309078e23da020c35f109e29c2001c76308d201040018a6506ce2adc1b6837306be2af44dc8aa905ca0dec53e82b51b8a018430e8a8b055e00e417042e581a60d2c1e384010625000e0208003061a10f41738a590616291c3b1841f08360bb424f845905ca25e4314863085db010421e800305ce0c2c523841f08320a4c503860505d90b9e185830d0ec611a41b6837306be2a1c4d88a9f00c20ad453c8e9b08a611641948293128a28443268ddb05d9018620f841b11b5000e21e876308d2107c20d8061066a129419882b50c563714319861d055e000c01c82e712d112963b1846906be0dcc1ca841f08320ac419786370c3e0abc326803902b10cd64b08a470f3a1f1a198c965066a29ba030c43d00821d8c18384a514b20d6c52783711332034c20f841d08320cc431a8dc5056a29041bd8e9b0696114c177832912120644061806105a11296234836d10da25d221ec0410ec612b421e8307094910f6234841f083210f41b38961148e18143e344ad861a1296252836706ca2962252c94d14a510f65298971066a2a12054c6390c5501063b184690836107402080a9087a00e41b3833506be0abc55b8a8b155218741b68dc5157a0ad41e38a7d06f623da21ec04101521d8c1af897d15520db455e837308790b861708aa9157a219c1e384591c1a0dcc4dc433580721f1c6ed82ae833319d415740b589c2168a054c763083e106405a833108d20d9c20f841b0c6a18dc6e28dc70c3e0ad4157864d06e600ac001803906da0d7c173819905b602a40acc33512d502a60548159113d0cd64648965125e114c4b8832985a627ea16dc969150e22bc540419988b212ac5408a6f150a3a6c4d140b58ec60d9c079841f08361064268849f08b212ac19786351b8a371c15a82e506e629bc54289a306be3a6c540404194ca203c020896101e61d8c4b786351b8e02d44e787c7148e12ac2688a7b0aee26641b88a58816b25bc31a8dc5056a2904154892b01e61d8c20b885303be281c0cf84ad135e271c27084e30ae629642d1848d08c60d6c2778a4e808303cc3b18329105a134402080b5083e106c20c889f0332243a020c41f08320cd431a863d1b8e17d473c8a0705da291c05480410092011c49c89cf05b62662176c41f083601fc25282ec905b107c20d882c90f7107c20d841d0832246415d890e865303cc20f841b065220b624f84ab095a291c503807f0f3a0bb2194c41f0836107426885bd1d123a441d583f9120e11fc26d8328901f2994079841911aa107c40784a709560ca4467480f8836134477e88d28f7b107c20c86718c0a1ef2282c6370c6112fe2dc851b0a7910f620089b88877107c20c81e5065e18f431b863b0bea19c43358de5097e10ec21e8505092903ce465880f105a03ca429c41f083a106443e887710fe226443d482d94be107c20c8853148e0c1c19786351b8a0ad44168a4090a7112420f841b0f3a0b9417384a500f20764503479d883e1064302c79d0c6103ce465880f0ec6107c20c8a6501e6181431a832e8c0b11246e3863f0f7a291c3028853149d03ce40788cb0ec6112c4b080f3062611f445f8a5314be107c20c8a65065e18d46e282b5148218f42ea8449130624e40e38a07130b02440ec4983808a0174169807681e7203c53287630832107c19886351b8e1ef4523863d0baa))) (q (ReplayFast.packedGroup 6 0xd161d784be82932d240ab41398022003c0a48138856b168c1e982b4867f0c1c6e443358cea0cca198c3f7069d0cbe0fd8264842f136c3c6417b842e05ea196c4a70952168a195c51501f6189c719432988e6103423743278cea372a191c8410efa0ea4421431799f20d5468142fd891a146c16842f9816602bc18042f185520b0408182f085eb13ac0fc42f1871e0d1423142ef80720bb62358485133d0b9e1d080fb0c4e0de2172c5b9097e1a5c168421189b63c3a0a6c0b302990026275821100110aee2938c3a82f705ec62e4145857605120f9cd2d03e62e4a170c4b3079a0c0a15ac4ef069d0a9e106850c837718040ca84eb018e11142df81bb13910a6e2128e4e841713c4105426b87120b42134c26f0415098602187aa846716ac09183ed12a907de2908249049607f413241f383c63312044c1d501123c0a0f7c3c9069107b65a283611705076e5418bdc838f182c45141bf8d5a1aac01441b9830e0a6a0d2ceb502fd066622e844f09a1061618885df062d05ee0d1821719d6084c5fb416b88e211ac23a8d9082d300e40cc833681a3366c5e68162819320746658c5b03be2e72005c17b139a0a5c0c28169034a05ac4f8803701a2265c0058a1d14d20874064885c8017080c14b8213037e002c42e40d182f627340b5803713e205a40d2818504060a5414b80d1143a06fc005885d042a29a2005c19503e607bc0dc8705001506fe14b885503de215a0b5c169034a05ec14a895f1d4a07420b4c18502f627342cb858f02d605cc14b81bf12be07440a78ea1038e28140f081cd14c61f240b484bd14ae0f7421a889107ce224a0d2c2970fda069450e818502f6273410181f30466289c114899703a229a401d89f10c3617b436d8203032a076a0d2c26b052e08343f680c9852e0a547568a4d054e05ec4e6820304c200dc4f880c9032a06942f681db8b7e06e43f4418582f627341018195052a0a5c0c281db132e074401d89f1037e216438381b903da08340d285ed0b7e031c0648a1d1d5a29320f6c17b03b607440df8997139a0a5449e885e83b7061414a87ef038f080c14a81bf12be09840a78a1d050a08cc1148a26837f05ec4e6809503ca0cb47538a62830b0a5c14a881082f7163c2d08ea9116e28741018185144e08cc0bd8295052e167440887ed039a281475381db062614fc3c84185844e1a540d78d1a82f705ec0c285ef1439061614a8807030a05ec0f782271005061614b880482f7080c14b8a27116e2874119880482e308a40e8416992be1d9c0e84167819e394a004c485046612643328daf0c0206fc00481f682b7056c52d4161832e01ec2df415b82b62b020afc1951e55056e1b9835f13662b0c550413582ce208c41785b10b5e21044de8842826315f42bd833b06ee0f0c079c64b0c85036e0c28ce4818b04d4062406185b20eea020c3f50bca185a001c7630006010403040c5826200a2045c18d1bc1018655a836714bd010620f841b083a106402080610116246448780c506f63c32069c325064e16640bb83928117036c020808b01a60c92045c08b00061d8c1698a5f129211d433b40d389b6036a045c0db008201840ad815f055a03cc20c80d30e72022a0afc41d08320c941bd88e082bb155c1ef415b81b60104030815b02be106447683fd11a9056e03083b3008205a4079806101b610640ae82a902b61ce40b0415b8082036c0b4815d07020aa408a806101e6056c20c859313221ce43e988b909ba13e43d181ed01ca09a20b4c0f30082018406d8419055a0ecc1bd8341064a1ce426e4165864a0c9c2c98e6482bf0f5c1ec85931ccd036e20f841900c21074484876301b6245c2818915075e237208ac1371c69036e20f841900c2000c3b180db07fa23c2045c34109b90186001876300c210cc06d406180c216ec21a80610762022c1fb815f083a2342045c0610762057c045406182be0e5400187630836107408a891b0f5e140c48e85fb0fc20394030825b119904560af80410ec610740b2811514c205a208ac41f083a04520b2c5b702c905a647d850311f9057e3b1800307560eb40af81690836036c1fb81c682d3100c06d416587f205941e5415f8756057c00187630836036c1fc88d282c30c946e4837b058e05c40ac83de82bf0eac1d6876311ae140c46c415d8ca20c920acc55b0abe118a0a6c4db1b9101862c1815b02c215fc26240418082000c55d80610ec50516059832a81b72aec030c36d14bd01063b1841b083a1064030804101b62464201891d0a06246c1d888de81b7107c20e841907ee0bbc484404180061d8c06d83c70081045648585031219036e030841b083a23da069c41d08322382062c00300821d8a045c41b083a237a030c159018a01843b1841b01a6022c0478303056a031403080d30116023c181830901b601ac4ff40db8836106406287b501a6022c0b7839500061d8c0ad81610afe051406d834f06e604542ee8683029a0ebc490850b02f63acc452824d06d222ca0a6c41b083223920a2c0c500c2034c045808f060a05c40b782ab01e61d8c0ae832b070221ec163841908361d740b9841702be0dcc1af8145134d034e06282ab01e61d8c20f841b082e10640b3816902d610cc3ae890f01a60574195838110f60b1c1b9835f134e05340af417b8b06056c0b0857f1b9d057e2078ded0775) (q (ReplayFast.packedGroup 6 0x176c322811706ee0954218415382760efc21d8405046e1bfc1c482a905560ab40a98d8b1ad20c6c1da837501a611320a9c13b077e10ec2028121046e1bfc1b0815302cb059419d846e82a70aa418d815317f50c7618e8003078212dc1eb87650b5a194c20644b780060e242d3856b0d1e1a242e5865f07be327c372443b846e000c37f838905520aac156874908161d0c2d385030a9a10ec19d87411296034c389873f096e0a442898255063a19f221dc2a9055a35a418d84170e7d0efe06d82ab055a10ea090c0db05560ab409083bf08760efc09082370dfe0aa415684bd0a061d243b084dd1a62153e18d840889bb140c1f0836306760c7c3ad44bd85520aac1568d371aa2059419d84bd0e7e034c3a044bd855a354409083bf05560aa469b816506761bfc202846f882e11363a884bd0e9e106c35743bf824208dc15482ab055a0df423783c51aaa34dc6a883bf02cb105c3a64121846e1bfc15482ab055a11340b2846f09ba140c36b8e8f07d63534699833b063604843ad44dd855a35546a883bf0da60fd4747446f81b61bfc39487250a060fa46aa416581b61bfc15482ab055a04540b287290e42140c69b444d81b60aac156844d08bf11bc38f444d8dfe009c00a82ad089a354428186d701da1afc0728bee889b036c15482ab055a137469b844d08ab103c08a84170e41113626e82ab055234dc06d86ff004e00541fb84f9089a0cec36980ed0a9e1002226c45f004e113422d8455002a1b4407686b10a9f03945fb44f985520aac156837501a612f43a886cf1de21aba26ec23701b61bfc013801505520aac156850306c61ca408a876106761d6c069875101da13e211bc0db0dfe009c00a82ab055a08dc69d8d430a060d6c1b187290e92153c5f581150ec20cec3ad80ed063f0aa4156894b0e360e2420287650d7e10340c484af04aa38a211bc0db05560ab42ad82371af20d642a7831f08770ffc08a871e863f0ab415582371af20d642a783891af6156c18f84050e861ccc19d83ab0e810c7e15582370ab60ab46bc83590a9e0d845ff81510552358454783891af6102c18984b900061bfc15482ab055a0ed44a580d30876169c26e83df0ebe0c7c3a744dd8dfe169c26e86a10e2e06242b58bbf0d01137637f85a70006036c289841b0d5e100418fc31f0b0a15aa20dc513083510ee1c487650d7e1c6c2d681890f3508de2ad86ff07120aa415582ad0a06141c1b6843b06be1d242a78d5d080a13743b28dcb0d7e0ed430e8375129610346e2871b0cae110c11b455b804e005415582ad0ab60d7c1b980ed17f9156e013801505560ab46bc836101da2ffa26ec2ab055a0d7c26e454f85560ab469f8d7706be35f2215c5ad0855131615582ad1a720d7c6b8442d855635ca201cd491b060d8426243dd85520ab4391894b0e1d0f1613e86c086cb03b440b40db8dda036c6d083dc81b70d9420186ff01b610b436a436581b60f141be855b0ebe0fa41b243c5878a036c37f85030e8a009c00e8023002a1ecc0df441b84aa1dca1e2c3e107fe1bfc06d842d06cb036c37f850305520f7c3af841b024a0d941e284170e9e3b6c190831d1acd0d9628185a70a9e0d922adc0db0dfe10b62a78b311e39036e06d8702881b1a040c486be8813105c3a8440382760f7606d826705110486069875081b7036c1fe86ec81b7048406d85fb1c761b9437f85af0712009c00e8023002a1b3477c81be827f0f743a0412181b638ec3a140db8dfe04fc3af85ad07120aac3a184cf0626103418780950da60f8409080da827f04fc20186e507c61bfc1c482a9055a10b43a0894b0abe1c4a201c745027f1bfc20184cf024a0aac187831307c2102404a813f0dc9100e26782ab08060f8c37f842d07120aa4156855b0da2252c362855f0dc9156e1c4855a81ff0cec07f455f84a619622adce1b0dc913e618d84f88a5b0ab46a283731b051436601835f17d913e61548bfb06be2fa227bc2a905560ab45fe8c0106362fe226ec373174a05445fe44c581da300a260c5ad0d650f5e15482ad0a220f5a25fc1df17190e5e15582ad0cbe3a542a6839687bf0aa415685110a260f7a200c2ab055a100225ec2a9055a1c544a5874a895f0aa415680fb01f210c21ebc51308610e9615482ad0a22144c1eb43998b6216ac3b24317862e0d9c1a98d1c851b0a3437243978ebe0454393438987120e5c1c4839907361aa21ccc399035612f21c4c3a5072a0e2425784bf087a1cec1d4873c897f0aa416a86a8874b0e943aa845f089a116c22a86b1074e1d640d58734874b117c226845b08aa0e92204c6d508121d1225ec39b0d790e5e1cb839b0d710e961d286b0896f009c00e8023002a1a6c20281be895f0e54768858905520ab41c6c4c1071912b66268cc503be2e4a253c1750b45129616b801d002a0aa456244998a3a091223ac31b1b96376c4c0446f822a104a21ec2a905a90b5e16b86e888770aac1568d3d06be35d221ac4871e3110ce60583611b1510c638d894b0eb50ff61fe83ca82bb0aac156815c883b0e54348441785520aac786440d8556100e05384090629100635a81150d450fee15582ad0e3a045439b43df8e32252c3aa43dd92961c4a11bc607046d0f5e362894b0da10f2e15582ad13690f1e1d783898a363b421bfc3fb06fb04b473543658c9218321a7c4f30691) (ReplayFast.packedGroup 6 0xa7e01d885a84d7123413541ef89e607ba134c0d904d1093e28b8a02846b093c11a429189621742146c1810d2509561ff830484a302cc6e442378342067407c80fb0dbe0aec37841eb9cea347c0f541bf9dd21cc40c486a482cb17fc327415f85760ed20aec4610342113c22e819d08ae0aec0ae825d0d1505760d0819d05761184227845d08ae12643454153874616a20a8c5b51ca904fe04c828481e703cc2e2412181b6150c28e825e823723b43e983ed11c904662cc858b0a79045e5f88357083a10ca07fc48702bd03f61f583f507e2248a072c3f30add034e1dd8d9a802b30fc620831b1885000e06980e50dc20a4400a800307120aa434c86ef0dba107c05686e901fa06ac379869f0df603ec28a88e30312175c2ed86410b8e195c07f811f0b521bdc0ae870281cb01ac60286e881b716e429e40d38dd2000c06986e504ba0aa4156894b002a0e2421e83b101b61ae477586590d7e0f841f183cb0d69036e15482d9030e00541c4806b01b618542ed8119023603ec074870a81b7005414c40d38dca129400a800307120aac3748c050762352c035802301ee05bc05e80d30d721d140c3811b0626133c2ed83991cb1034e00a8389055619641f08e6b06220f8c3a140279d822ca200ec51501fd005634f8003004e034c00a82d705520ab406d894b0765005600e801500ee034e126800303561b9406986fb0a3a039472b870281fb0f1c00140e58b6614fa06dc6e501a70944370406195a627b2013c1ab0dd1008e28e82488007008c36180270502000a013c0230d3e009c0c486ff0006036c1c4871f0d8e01841fe872507c61a0432b85db0cf2045c07482830e11018634f80db01f203ec1ee40238dfe1a7c372825b0dfe009c2d6869f00460aa4713806b00c20b5a013c02300061d141fe875f0d3e036c39386ff07120a0436a8efb0dc9008e15482ad0046000c2db802707560e32013c0031c761cca011c0031c7617ec06984170e7e1b34013801d004600540df80ed01ca13da069cd9702a1000e09080fd0dae034c0018027002a1afc07680e50a1a13da07ec0fd02421d946d087488243036c12a812107ea054c09f815104aa04841fa8da10da504fe11b86ff0a06169c069841f00060aa4156854d0ad610b40b28a970d120c8432f85110a2604fc37f80030a060fa46c386ff0006140c12a8027002a0ab4202840284ab08dc37f85030b4e03f4069841f0006036c15482ab055a1c9c14683df022a1d7c2b58d670d120e5c1908d72846f0aac09083e109720fa4187815082a70aac156811506fe1b1a090c6ff0a06000c1c48153046e153409082550756361212ac0db07f508de00186ff0a06054c54b842d01a6059419085a7083e0aa4156856d0d12197c28785130242252c76883ab0e2105961548d6682a71bec07ec0030dfe0e242d680fd0e060fbc21586550cc6054c37283890dfe000c38183ef0856195c33f80db1db2096c0b2854d0801059637f83890e06000c1f7842b0b5a03f473641538b0215b207ec6ff0b5a10a4069841f0006036c1c482a905560ab4281850b0a0e13f4360872907ae04543b083e30856195c2e58645098a0b8c07e871b052203fc3ad815306be0f0469783210cc1054e15682ab01b61ca408a874900061bfc6c0852d063e103a07ec2ad05561ca408a876107120a7c154894b03f61d6c19d8d6306ee33bc15980fd0155054606d82ab055a1c7c08a874281a7054c00180db0dfe0e2415582ad02ca08dc6a48d831b0a0d641b08d870a1a09542d380d30e421d3c08a842b0e9a103c32a81510cc60c4c25c856a81a70aa415582ad01a60ed212ac2a905560ab43948751022a034c3b0833b0eb508de37f85030811059600180db0dfe0aac156871f0e921d1408a850307de102c6c341538dfe0aa415582ad0242034c27c8da10e7d048600180db0dfe009c00a82ab055a048428187290e921d6c35f81151b421d8407686c90dad04860018027002a0ab46a48d8306c20d642868d8701da0efc2028d9880071bfc11b812102a6059412a832500060d941fb831d063613e437b82a905560cec786874a863b0d84013801505520c721b2c12100060d8412a816502a608dc06d8027002a0aa415582ad081e045420b872106360c760768bfa800709540b28153046e036c15482ab055a35a418d84550dfe0c7409082a904aa0ab46b482370636054c0b2832509f2000a192c0db05560ab422f4003855a009c00a80ed181200f437f85a7055235a418d8aad07c2036c22d82ab07ee0c942a6800307861924344856b097237c4189861d1b8e28041498cd8864b1b4c07284008007169c00182a90556048c2a686cf0d360e9436883251d0e134c323431d855209541568d690a9e08da12ac1530dfe140c090837306be009c00a840901da13da0b2c1530242009c00a82ad02ca09541ac836484ab009c00a82ad1b1a0dbc0768c0882cb009c00a82ad06da0d7c1b980ed180d054e0a98e4502a60f1412a837d046e1bfc15482ab055a05943a2828d0ebe0c3c1f48569097236343aa831d01a610320b2c153078a09541be82370dfe0aa415683ef1ada363418d8164881b113419d874c878b0aac3a480a70621095606d86ff0a060f1439441538276048437f83e1077e10ec20281530a060d7c1b987650d7e0f5c1c482a9055a062425786810cae))))) (q (q (q (ReplayFast.packedGroup 6 0x125e24b82d889370924125821f04c9125e16f83af1e1d12262d982e8890f0e5476541ff83fe09ea23ac5910a7911be25484638aba0d9214dc29b0a460d92230c7b1029504466928bdf06e633ea087c10f15a20444570435b81be041c3d8410d86b61cac08681da88bf043c56c437188be11841b783711a05118667e83731a4d117e6e68bd906da2f8222ec0f305990fae142828b0aea0fac333445b8a4a14841b2445596320784581414382860692227c0e10536042a226c01f0215111600183f28883056c13d82130a5110fe139808d1c7d10f613980e0887714e429d815a88730fd40704433870214a2218cb1b19963374668842d806611ac701442b8b72109e1e0853e87370b641c182de832b330465b8cbb197a321c65c8caf196a12141518055063613b40ca846b073507b60f68b8a884b005c782442384623772210c1c9024e0ddc070441f88e20cd4326441d8b22161c29f440b856e170c2054007866618d46e28dc7000e111220bcbc116b9103618d8409929e02a60548332880b042c070431d8c3e0c6c18e440387060b2a200c46b133d0ffe2358a171b950ff60288485112d0fee05f80b701c10fe60c6812b02ad0fd606a810a87e73ab411743f18b7a0ee21f5c213040d0f1e1e383eb1746077c66843eb83c207945bc43e989660c121eac3d506090f8e0ac809a87bf0e340148351013e031417b8092878f2d5c63381e31849046e08d838987e60f943e84363811e0c0a031c2bf1e01017e031805f01c10d6e1b1835b18120db45f7435b86b20d6c5fb436391d6303a128c599091a0944166403b80760f1a079c03b01e502d601d80b4865b00ec19642b580760ad20d2c03b03490d5601d8e5e811300ec044420b8076082a0b3c03b02cd0d4e01d87d8867700ec35b433980763c1a18ac03b09dd0ba601d872e857f00ec55542b78076151a10cc03b1319084e01d84f0816300ec058420580760afa0bfc03b1cf505f601d838880af00ec02b41798076222a0b6c03b0ac1033e01d80ce82b700ec2d140e1807605fa04dc03b09de37d2033c03b078e0b3201dc0670136019c01d817901c2254c56589731c1614ac4db8205145a2bc44ab40e180ce03840ad84210846263c4c54007888210fc1748007056d019e01d803d00ce3a0c4db40678c3e36e401d89b7145a11ac24b403b81c2056c2f8817d061a019c1098a5509aa290c525816d14920c6c4db89d304322744516821314da05e40708421084e00ec297884b0cb2209210cc5f11512019a0bec5f101c2288c0ad416d80ce084c52a84d502fa29b41ef80e102b6364c522816d1412299c4b181e3094626dc51688f90cde08620b6c0e102b6108c2138ac880cf26dc0b6806712660c544e8406782f2178c236816d02f224ec4e8806703510c562358067034d084e4fa821314da27041a98ac31561084e4fa836706aa36fc4cd416d842610842128315132a0ed43d889ad02da2ae44a1802f136e11a451e8e0514ee0d8c5538a9c862b084c2c6859b0a7d0876113828a84272a8c2f8417d85420a8c521417982f208346fb85f082f30834070815b1c5605e40be898b043a384a0bec21313d20d8c4c3417986722b0c1094175801a0712075c22501d50026297800882db05f40bc816d02ea0c5210ac0790051084e211842504262afc10a89a8862b17ac4a1810d1359038607083e10b2a16342128423084e15e418a85df003e0d2c19d83fd15610cee1ad83fa81c30384210842301fa0cec1f183e90fcd0cee211842101fa1f941f787e2862b038418a83f906760fd41f584210846109c3ee83f1121d0cee18d833b06b60ff61ac8a6c87f32a441b68a4886770fe41b68dbf06750fe65588aa714fd0fd62108423084e1f7c1f187dc862b0c545498ac315320cee1b8898a862b0d6c54c403b807627e2070c0e113160dc41b78a6c81c30cec4ca814f01c2026c4ab83f907c20fd418a860312fd0fee1b68a5086770cec1fc83e102da05d43c0433b87f603840a78ac30676026c4b643c9830e0f221fdc3e308461fea19dc421084a108c442833b11110fe61fc842110810a3e14780ad0bd238f21fcc42307c620fa1fac16d02ea055c49380e101350f9e1f387db07ca1f5a1f3c3e707e6240210acab1043a2762109c2131382261c10a899284272574512821313d1019e028805300cd0f7e27484eb14a21edc51043dd87f2178205ac4e301690f5e26484cd06c90f2e2ab8e5a879303ec2e043a187423b0a1e1c3ff025a0f0a050c3ff01420bdc18843c780ca2aba1e2c12702ad0f0e0c687808737179c15b414181060502074c0e904ae0e6c07d8eb90531098624e8439093503ce244859e803b03cc00e4003800609820acc00302b1031600180c48253000c09441278006049a1e0c0030a6d0efe0018e368763000c78a43a5800638621ccc0031d910e5e0018cf2871b000c7464389800639721bfc0031c410df60018e1686ef000c6d441078006041a014c00300510d96001846286c3154c5b2435f89e60f241a8435787420c8219fc4710d0905761ca820902b902ae06384eb01550c7e0d0819d08ae067c18f4325991e077c5b9415181320542190c1870cb90c7e1218ee502de164413d431d8c6e0cca171c79f182906d610181b502fd0b5e28d83af0a890ace7968c14855b05cc25342ab88e211d2154c0b3067d) (ReplayFast.packedGroup 6 0x111c0ba44ff8b7216f4004841105b60b643b8853b0776149a208c2d90a99002634c85b50b7216f42c481a300120aac53984471c1e0fb61f682db0afe10442e38e69170910460f18cc705de322a1f6c69506262f9c1f6822717090fb653984471c1e119434a820d1cd2088c1168cf51a1a324c6828ce317b60a8401c8dcb094201f429642ab86520f1c2a38b57189e0b6c01c8dcb0626317c30e86250c3e1884250807d1b8e175431b8def0eae025c19b84bb077a0f9409d841118c5002634c85b50b7216f42c481a307da0aac00484ff0d2a29cc22385d18b8e173e734822d17262e0c1b98b448b8f1a5412685c189f2196a27fc00905b616e406484ff16a60994297cb6504520dcc5a044ff80120b6c5a784a316c2120c19482a30a5e1254332866911f237bc25d84ff16c914be2978b6480130b6c0f185c10d2a29cc22384651c1e171c2d48ccd191239a4111810f001232c22e3c20d1992323466f8dcb1cd2088c116861d198232cc5e8860110e9171611184dd051117060f182db184616a461645bb876a04f22d6c16f08410aae05c80c10b120c4c2d6846708461a5453984470892383c155858d17ce089c5c3458d926202a42ca42ab8d2a162415585211cd2088c67b8ee50f210aae0f18e0f0d2a00e46e582ab066a187430f8dc50c6e0cdc2db807317ce16347348cb88b1b163c2c481d9003e02340708227192a088c2218ee51ce1108e2118b5516b224c42c64423884614846284423807237c4155861d0c022f9c28b82650452087c131820d18e22eec2118c368b6f225445e88d90b6725ec68f829c8b5b15ac53984471c1e16b42d8cb7101522e9a2d6ce0f0b5a0aac0548ca08b5b1a5473482231dca1e44688456b96c210be63682ab18b10fb61f682db108e1a545398e690446111c772865b0a890fb6189842e85d72d6c6298c6b00720abc250807d0c3a18943108dc70baa37bc175809709760ef409d83ed082231ca274cbab18ea078c34a8a7319aa111c16d8e6904460c4c77287911a2d11ce1e383e785b615320d1c59f1d5e11cc0d185ab0ad60f1c5d18d3505b6372c1898d5f0c4a187c03e85d50c6e025c19b813b051213a46b58dd307cd15ae2d58eaf08e6068c18e84830ad60b6c20080c88ad716ac18985ad173a15ac5d445ad83be166a18ec7bf1762355c16d8dcb063a35fa2d5cbad1aca351c6c485a989060ffa2cfc1e503c2068c2cf82db078e03242d1c58316fd167e18981e10b372f9c0f4459596d62dbc2c6c31b066916160f281a30a8e2e645d585838906160601f84008aff2e840f18cce8afb1cb413244c395fe2bec57e80a909850cd619a8df08a0b2c4c18d8b1083cf062c0f343cf86360ccc2828a0087472cdc5998b2f0ad62cd219fcb0b166602a459a4005867e00120ffc6fd07461be2034c06903fd0bfe0438309079e0bfa2bdc37704c515d60558c3282bf087c0af456f88520ed2261c0bd15e502a6261831b015115b61458289043e13722b5c31b066a369a2b4ce4906ee126a2b2c0bd163515860288f0a8abf37ac18283d50c5e3b522adcdef0ace12ea2abcb1503c22bfa2a9cb0f03c22be22a8cafb03c22c422a7c40f1c611536189882e8a8f31840f28b9e821f34045c181e3196901b66f886250b9e151c0f18b69021e01b22a3cc871bfe01b6028806c8a8b32ec5c481e31a31150e5868b2903c62b62293c13d0226121c2938bcd0935084e14b836508b6084c772453b8cb6098c28345379142196444e400598a2313c18d83330c6a18f46e385cf000a01b2296c1bb0c3907a64118841107607a440545218636260428283328a371de43bf8e1b0ed1145e5a98c3f188230f41558c4a8a2b310c5c481e51a31144e72088ec8a232084190877a8a1f2d840f18c2c8a1b278c0ef8a14880700ec20180e08a17149c084824904420aea26ac2c90596111c4c444b5997e348c0f18b8c84e704f4068811283af075c14b827504e6135213cc2970212149c070827902b5075e14b81d7011212d411f450796fa141c0f185508a0f2d4c0f08b7483ab07541398066885f1df44208843085e208a27ec95b09f3088c77244f78446089c12341d583ae07542288ef689e727142fb8434895315cc25484d089e316e42b984cb08760f42277c109040913b63b5876f0f2e286c3d342338f4e1e5c3b682330f41117e22d8246821f043c22f41dd811a0772210c28b09da0a22146c18d0511039614685ad177e039215bc18d028e028c15f8420847711bc0b6823b04f507de12581f70b220dfc1f5427f89de0a2a0a0c29504fe0ada023c047028113be0fd828887c70f8c0ad4463843e08a406f416d852a056c0b68462887b10f4044443f9cee10fc75380af01c10f461e0853c827309dc1e8813889db087c13d4129814e02740cc812889d30c4c20a42919d4e0a4421d41c99c4614fc28e81c884eb12d413a44dd8ac62fd21c2c4eb16a1028600f83af01420d2c1cb426b84d60e1416a41ff813e029c0148289025e07fa148ce770522113600b844c89ab038411fc23f02b5131601d82d084eb09d40eb43eb84f60a2215bc28b050a0fac263845b056d12f61c083b4896f0f0c2b244b38b92111c77244b180be07020abc18d02ad12be2c882710495129e265857308b6056a252c287040236f224ec25d0a7d04fe09f828881c71df43e080e31019)) (q (ReplayFast.packedGroup 6 0x105a1d1c00909ca135c0d1817b0c1202e406085a10d32072c16d8f05062602340d480e105aa0ebc2268ebf093209340f4437d892a39846e543619cd21e5214fcb4f16862e046ec8e47053d08ce28781e103ca2dfa0d1c00909ca05ec26c81a31cd2166411982eb0d2a043c1b081e30b9d0d865ba85a919810bae2e0869484671a5416d8eab06262f9c116827d082a0dc20d4c8d50b6e233a0d1c699001213940bd859903460ca40d481fd04ca08cc16d881d04520bac0f1852e85d730c41b98bb484670c4c21182ea83fb002427284d90b2616640f382db0a0e196c1298ee503fa129411941fd83fa08ce23e837c82f7002427280b90182168434c809902f63a4471d840707ba059c40980e303561532071c69504ca2f9c0f381e501c62d120bdc00909ca135c04c80b901821a64119852b0d2a159c2cc8329074614fc0bd881d0a1e120c24a866b0cd2188c6f78dcb0976128c5a7417b849a1a54194852b0b42166416d83130a7a282c1ca83e102ce3afc29b817b06c2247c6e584831cc50e8e0f081e50a7e093419c82db0b46207219cc31303d108ce04c86950c1209942cf81e705b6141c32d81630f6216ea0f3c31317ce145c28a41a989d22d842b581e305b630b2004c6990b4a16242c3858f0b6a16e42de8009017a08cc0f3809506720b640d44339966635bc018846d07fa35bc16c8d350b0220c44048821106a120405681ea83cf0e8c19c41a99042079c41a407180e206a4608820d12490e8e12c895b09420bd41d144a19aae26ec60883731b21096616c805304b206bc2e4844708ca128427e8815085a3402250c1a71aad0966194825919020e8e2168c5a84b3014c2908d29035220dc12c882086732cf424184ff05460b6459786e708d60ce41d1895b16090e8e1d1808713760e2457783fb028e14b42b6828b05122c7c182820d04ce127c0558b3e86732cf459488150b022c140d7822309650bd623685208467002405e85bd0b7216d42c785870b121a6411982f505b20ce44ad85c908ca111c16c81af09fa10be40a81c31a1233d4649833f80660ff219cc95b0bb22c8a17ac4ff0aa20b6419486e7067e313c326861d0c020ce44dd838917720fec0a3852d05160a2461a820d04ce031c17a8c68867315a461f430995ea0f3c57e400785462c4c28284a1000d0bfe66a81e118e908ce34c85890b0e163c2da85b90b7a002405e801512b616242c785b50b7216f400480bd0d32161c27f801505b20c24194833f0bb61024373824d054602fc04a89bb07120ce41fd81470a5a15b41458289041a099c17f8483085e157c24f82330b6636dc62e85751b6116ce241861f0c4236e431b8def092a0cdc6f984ba885f37046388c3701562eea17fcc5918da320c17f836d18fd0e260b78421013a028c2bd433f83c20cfa184c95b05b20a8c2ab855306520c2457a8b030946120c4dd8ae7007a37c430e861f0c4223e46dc8def092a12ec27d8b068613078473e8da7066a187c310882f0a0a18dc6f780a7013e0c2419b856d162e0c141c4849f097510261e7831b081230b2123c14f019e3b4a00ac4ff085e16cc16c86e7002a091c1fd80698b92111c02481af09fa38bc0e18068848f172402481af02de091c2ee809d07d7088c1f545dd820e3c5c1dc814a848f172422381af09fa205200ac2d90dce10bc19485db0bba0fec1238bcf1842107c32684a3028e005430f862105120bfc31b8def026e311c19b83890975091e12388148bbb0b642ee8bcf085a31222eec5271029176e63a842d18a5094e37186fd1dbe094c36f45d98dce15a22d9c2d90b6606bc111822d096620545908b2b06e62ba22d9c6e715ee15a640a852707f6091e123852d828e09bc1444527874a2f9a217c1e1085d14860188e0289ff072c217c2d9067d0dae01883fc867f20c44048821106a16cc41c42b99afe02a4656429d867e2cda146c42f18e909b62368e931c05062e11283ea811309b4146808882a707940a98c3e81ff08a407f818b03be2ecc1b58b4a831733841b58bd281ff2f141b58c8480fb16e42c486e70a7636ec2b44035854631d46358bbd187231e42338483094201f401a84eb018e02ac07f82671836022411e82b882a707942908c4080131a642c485b50b7216f40d1800900f61dc416c84ff031614b40a98d0a83170b643b8852702a708ac10e831311ae22f446a88d903160a7430c85cb02a5149e16c8527102a2ca45c88d291a0234642358dcb0c3a187c6e286371d3e0cdc1ba8e810772348a2ebc4f702e913fe62d8c8118ce10b4582407b80f629cc22384651c1e14cc16d85c709fe058634a8e6905462e446808c9b198600e46e58055044608b430e816119d2031c5f2453386262f9c20884ff9cd2342a208ce6904ab346468980a9193501ee0d1832918b632045b18c7718ce00e46e584830c4a187c2ea8db90c6e1254199831b18de0b6c617807b012e04ec145828904aa312c1148bc506e6321212ac24d0cb614cc6e185ba80131a642c485b50b7200243b882d908220b6c27f83010a5a175c12a8b848baf078c12a8cb68603104416d82d90ee20c04296825507f3150c5c7842d17050c0616d82d90ee214b42eb82558456087611385d3152a0874143800f08920fe412a83008baf078c5868cc1005a119c701452d849a2054293c249048e088c0bac1b11b66) (q (ReplayFast.packedGroup 6 0x31bc6e28db90c6e37ac74f8495066e3a441ba839f0a560ee463e40558652355c02981a6806f2cf45828583165d005661785650a423372002c00909ca00b405e84d9000a06bc2e482d908ca005401b80358b3200d201bc59912b613f459187951029005634c800909ca00b405e8005035e02640cd8edd0b42164c2cc895b0f2a00540c783eb02de01a2003c099000d00d64ad84fd0f2a10ba003c087113e2f5c05385c4800b0024272802d1dba02fc05b80bd09b2168434c80050aa21aec003819d036e122c5768105001a013c00b805f023e00d461282b71c5e04fc133826f026e30d45eb8c5f00fe0a94251819718c2119c627830f0066107c6db83e10c3a18842fc8dc70b7e37bc0e989eb019612ec309816518ad00d60f08f0b198d001e00484e5005a3b7400286bb08ce02f42a880bf016e16840038c1907fa00bc1238bb8800f119c0f0803107fa322a002c02d017a00242728edd006e1a6426c80b709ae00d4576848b020a005c2d080bf00be119c2418007009e003402a8005113e2f5c0538078800b103417a848308ce0a8c6288dc1000a309c6db8e2f0c3a187c310830f1b8a23e46dc86371bde0f8474f8495066e12ec1ce81890a9613ec737405585ea176a003c19d0b42155c15b813f026e2f5c1848193000d00de34c800909ca135c01680bd006a168405f8aed00be005c24581051dba02dc26c845505fe01540ce85a1006e0adc5eb8079826e04fa02ac19d0b4207840188cc9066a0adc18d813f19a604dc5eb400783c2001a01ac0350906119c76e82d900aa0bd403c83fd085a06f4418802f18a6308c0e6831b176e206c628808717ae03ac26e407985ea10b460b40559dba154c2c084c31bd62c041b68b06806f102463640359dba307422a8053006a07847858c58806b1584664402d801213942cc80350ee2015401b80791ade2e8c5998d35005a11ac1fe8169194901e603c807b173a10b4572407b80f6038c23584691ab5038e0168e0280f7120c1ff8b2e80f32cf46ab805302d6069a01bc03500aa002427280371ade2e8c5998c67078e00b42368f0507fa005c5768ca4806f00d402a89ff0ee2002427284d70b42164c01b848b15da005c15f8f0500c21efc1368b63005a04fc13d81fb04020a2c34684651c0500de071803700c209b45b18c1f005a3ca41fe403781c60b6c782829d00f209b403d803681c736243df82db0571015601a800909ca135c34c87710b320b64071811d00aa15fc0b081698bae122a0b0c46702c22e545b6833f15b9058623381e3162205ec645405585b2038c2cc8055091605d424e80990601015608e816902c2119c0d1822b0352079402a81e7094615340f883fd1e1600bc5a341f195a22b6c10e803d055e159c50c41e795ae0cfc5bb41e596d62b545b38033055e128c2ca86210ab608720d4cb99085a2b7a0d1c7710b3209245e583f882c32b8c0b08b9a82d31dc40f1816908ce120c0d182271b6600ac132852b092a19ac3118dcb161e0ff464441a38b3209245e58543190e05ee01683fc82d32c64664816180a63c2a08ec1cb05b638946d28313018602640c881a881c70b6423980e300c208cc216881c81c70b641f3407b983e02a4637403785462eb463b8d89194e064c23680371d7e01544e28cf10cca19b46d785bf0bea10d40f88500806b00d400484e50c1201ec6b78ba3194a0bbc69a407b806a0024272860909b2166403d8a7308ca038c0b0824d0a7e171a071c60905b614cc208824d0f2901ee01a832901c61efc064848300f614ac24a866b0c46372c6d38b6280f7038c42380350f7e0324194800909ca18242cc8699023a01ec214816916e627143328daf086a08c429d411d8c12026413284830192141c32d823107fe13cc5b940e3865200d416d85ab063a120c071852b092a19ac311863b06660c6c6a08c6e81c700242728035065216ac18e82db062618242cc869917ce0954132809900f610a419b863b0cd6271201ac0350012139430484d90b32038c1b083ec81c700d400484e50c120ca4071852b023a2d5c6328c19189e054e242837c823b07945ca8ba116da045601f82ec81c700242728035078e3c1400f82db06263bd42a3869917ce047421483370c6a18046e380e3022a09940a98b84822b02e400484e50b420304782808d01c2135c7258437089a08c47488ef504ce01e416d8313006a083408a81fb04fa139c20981f5077a1d5c67640e3862602641408e5301c504761e382db0b3e0aac0f3809904c900d600484e509ae068c01a81ab1c9614ac304833c806b068c214817b0012139426c8599006a1a5453984650896045473486950ba204741758337064e043a08ec2eb0a89045674880c109ca135c16d8f051dea392c189801f086e382408a827d082500d60bd81a308520ca401a8847103a08cc19b86350c6e187c6e58da703fa0a7c1324035801213942cc85a109ae068c74884290c1202e406084d905b63c147258313011a10dc0708ebf089a3b9413280ef041a00d41d1811d08462d6a08ec3a30b0a0cdc2c68637023a2e5a01ac2db06260794146842300690a7e24182a30452087c14f81e111f20e145b243a38b622eaa0d1c1a30a560024272860907460cf61b082a3065220741198483092a19943358dc50c46372c6d38df1169a2d3c01e844311f22d041ba833d09ce) (ReplayFast.packedGroup 6 0x3c2c0178bd8806732445e38373193900b61068cc1193233fc69584a3045a088c15080330c9a2f8c673861d018e13ac0dd8601039e07e2000cb27161200f4590848500021002013c009000e02f401b8005179a00d4013865b02c60924032821109ca16d42de87b10072013c1da8c7d005a32aa027cc81195a0144194807080730ed459d4027804e312c01c82e2806b001c0028bcd006e00d4129865b0a4e092201ac007017a00145e68009004e0b8c0288034808b326c6948b29067e340201ec20d161a2c9c5848b2b1642065c25184850542088c1168b1d15d202ac275803d018e073c3bb4039805a34a201acf0b179d00b6236836a8013001c05f80b7000a3a840048065087900260038ea1017a0214004829308a202dc708800505a20e6c05f843c8013001c1498ea108a202dc0428e11017e07540024007800a001c2dc869709ca005400385b909ca1a5c2958009006e00145e68039008a14fc01a802c808b1efc03082610cd617340228051064a307a022c74700de00c45b140399e0a005c016c497159d005602e8217068a3c3a003c007002a089c1324015802a001c0048037000a2f34016865b049209143b882230d2900b66808c9b172234a423584850072372c1fe861f0a8636e402e84950f5a14c41698d22802b001c00281cb05b600b40278053029a0c4c16682d117ce0b7c1d581e8800f002401b8005179a00541318265008a001c02a805d01fe084409e84e505a60fc2003c01504c600dc0028bcd000e01563b8849a800f0b6c0a681cb002a0934002800705a6082419c4045802a099401b8005179a1cb200ac037000a2f34022816304921dc4032821109ca16f400a805505a6207a02ac3b904e5005600482db06262f9c00a40458012196c00acc4b1a5200145e68c9b090a16046804009806e001400a80090b721a5c27284d90a7e14f4022803505a101161d782cd006b00342e94009806a1dc400a8037000a2f340228008806f16244eb4009802a00d4002803700aa135416f800904c6196c08785430a8a11c4326861f0c6e15bc19b4055806a1dc400a8005179a0c6434b80690b120116124824b0442099201bc0350ee200540028bcd00aa01e402282df070201b40028015006a015403c804505be0dec00489ff04c6196c01b84e50b0e16d403d81b11b660a1c2258011110d01ee11681da806f002401a8543002a043c238864d0c4237bc31285d513fe1dc42c984d7006e06c46d9844b0022081c13d813f050e0634773856701860be461584ba806f164c0cd8223045a02641cb80df006e06b410a4079806a1dc400a8005179a0c6434b858900d201b6124850b04c901a6004803504c6196c0878543083e151202ac009006a27fc68d8771002a003415f81b31b6637f41f585b501321392022c009006a346c00a8005179a0b34567844709ca06c40d985870b7a142c015804b04c6196c0878543043201b2004c035002a001416d814d00120b7c027805305a20ebc0224053801a005c6f481b2809f111c22889a10365011600a82db06262f9c01a800905be36940028bcd0a160dec131804503b23894061818d0be6076a022c4490366012c0ed400985b60c4c0a681cb006a346c00280090322166c2dc84df09ca109422e4035802a066c00280c1017201745398045088e112475e82d30412013c10882d109ca05342c785b500a6038409380c50069014e002805d009e08442728589002a29cc22380451d7a0b4c172802d017203040298e6909f21a52029c16f000a0844272858f0412066c131865b089a0fd408581a5096a02c41ad404f802a29cc223800500ba011475e82d305ca00b434a8bcd0a16098c32d81f3096a0d9c0874037845a0fac09d81ed0072025a01ac08f0a9d00b65398449088e1a54002805d017203045e682db1d5607640a68295011a379c16880e105a6142c1a2838704c6196c18b814a802b00b4269858b0b26168426c84db006a0054569823308ce00dc0298ad3092e03240278f0a80a71dc42cc8054806f27fc3b8800508ba2084404883100ce003400c82bf015a064441a81eb07fa03b46ca4015806a00b426d80051e0a005c5678497006a00b426b8e250186064426d80051dea0b6c0e587710b322f3400a8263062600da01ac02d09b6162c2cc8005018202e410b805d05a63c3c10480350a7a14ec0848054806b16840e582db1e0a0c4c04680e10212046401a402d89ca16242dc802d0ee2014c02ac005179a126c29d4053800a13942c4858f0b6a16e42de802d05b6053416d81cb0ee22f34189803701121b2a01bc249006b1e440f4402d805a13942de85b90b1200145e680c9006a0b4c29d813d093604243d84035805a211c2728005006a259c18c8335005601f201ac5b9000a2f3401a850702c6196a01ac5b90b1200145e6857c805b13942de85b903960b6c0a683130b350056124832f049500264ff80c300ce11447124007800a0b6c0a68de708a2392a002c00909ca136401680bd000a001c6b78b33002a319c0d785c905b2119401a4015806211b41fe8ca515da013c0d38d34800f00b405e80050012139476e84d70d3200540d78037000e256c2cc879504b1001e59b8007079e2cd201bcedd0861005601680bd000a00242728edd09ae1a6416c8329002a00dc029805505ea120c63b8c5b1b6e0f3c342861d0c3e)))) (q (q (ReplayFast.packedGroup 6 0x77c62440219c921d4c1f483d502fa0f0c2e18288800f000c707844700023a6427181790952067402d81c108a62f3405c80bd018213840038069002201d41888021076e000c74c80c1017200042718e0f02f2016c0e0819d09c202f422384a9000e01a41888011179a114c03a802106be010c08b402f89da1e82010c0d30662252a001c0b9017a030400084e309c201ac00184cf09921334029830705b63a44010829700da116c24d80b502de04140808109005e114c249806700ea0b4c03483df05ee37ec138806f0489019e24d8109020205bc14b8e4918f60ee40be8da300c30d4408b402f88b6084c0b68265051208a40ab40218006000402983071d2201ac32d8067017a0004001805304c60b6c32d8049060e3a4427184e1004201c4169802f0f62325c62281151a4100be26684cf05820f5c28f816d050e08340308315005d01c632d82630006000402983071d220b6c05e83bb00fd008632d80030002014c1838e91017a138434c802100e601d416a807100520ed405d805107ad01c6000800300a602f41838e910cb61a6401082d5076a014c00f8001017a000c18382db0cb6098c02484cf09c61384028807b07ae0a1c28f820d00c20ad4017c5e31b3a311a010c263099e138c2708e49030a00841dc805100f60f5c1ed8288804339240358021022600ba033c6e30d3a08dc0ff832080a701ac02986e300ce1a7411b86fd074e0c82029c003017a0c4400084e109c6030405c8007029a133426484cf00a60a5c22d849b016a05bc0828377020204241af817d00ea0b2c249816d051201e408b4053800602f400084e109c6030405c8007099e098c32d807100e601d4014805500fa0b4c029810701aa03341da8da1045e0a2a03ec07100e601d40008003099e138427180c1017a02e4003802900aa196c1318e77099a132410482d501061ec403e408382060bc42ce80e080e3098c00084e3018202e4001865b029a133c038805d010601e4144829508ba09dc20140838002138427180c1017a02e400180071cee082403fc7a500fb32fc25f8c4480e3000c00084cf00e201e414483b700f7133427184e100a20f5c28f816c80f336841dd40718cb6098c00084e109c6030405e80b90006001c73b82090042044c6878d07197e0f3c68a4021899a133c010800d00a20f5c28f816d0716111414340518a46124a010c1070f9a0e4428f83d6800f000426684c9099e003c00b801f0042013c75381dd04ea10fc0ad845b089e113429183d6800720bc03a80730172030400084e309c201ac001829700da00e403480070122023c070810917ce01c41698699147e014401ac297079a08fc01a4071800212ac268844b003e2754039820905aa0b443d482fb02960d44037c2650452045a01ac297079a056c120827b041e00d2036c1a10dc6019c15d869d046e1bf41ab86f080d30a5c01c802906ee015407040678dc61a7412d86fc800f000c417807500e602e405e80c10002138c270806b004200e40278e4304f22f9c00340519d220ed2001c82f00021384131865b0006014425584d100ce26940a2869905a608242304067817a03044178073007a196c13180010006014425584d1095a012403382d306ce052a033c051017a03044178073007a196c1318001000612b4024806b0d320b5451f8395038e0834030867b01ee04d44118e390ef901862f189ca80a303044178073007a000400189d50332196c1318075017202f40a6804f0052015402882d305a2082408183230bd50156093812f0511014602980d5019a12b411781c6809f024c0938133051100f613a803c8007196c131882f00ea01cc05c80bd0182000427084c70aee15cc748803d000605140a6869905a60af402783030dd60dfc01480c5068e03d2027c01f011e0142001c2630aee013c1698003134a28fc047801f0042387c02882c106820dfa028c10b0f5217aa001c0490ae615dc3758055012600a400183c500a2037408b405589c613840b982ad01e60dfc28f82d0809f01242bb84e309c2013c4d286eb0052000c1e2805101aa0364029c0e1036a28a451780a9145501461178285025e199a001c003019e28c41ac8a36809f15dc265801f0042013c51f808f1c3e01441e2814107e60a12028c9770506394a027c021003e024c0b9812702660a1410585f3045d012665a8b8303be30f2022c0fb064100f600084e309c20164753843f1cee056c135844c80730a5c27184e1098e129a01ac22f09ba0a1a017c77b0a2203ec4194007908a208c421877d107a169c1d04005876200a40bf8396800300dc00380010b7200144ad853e800b00042dc84e509b2135c2c986970012001c05f80bd006e00140198083028e04fc09b8305005e14f401a81ab092e103c1878f00806b11741648f01075a3c42017c0010b7213940038005017a02fc004869709b200cc0a3802e806700ec24b8066805f00042dc84e50132001c76e8037000a2f3409f85b90a7e11f412f8ee1073100b6004803b0842084423c4027829e062c14540098b1e16842724001800209941318009000e00dc0028bcd0e5a126c0b78065042213942c385b50712108405386ea8003002400380bd006e00145e68027033606bc2e48049088e1194016865b00020112016c16304920efc0328087029a0b42000c001005a08b4019805107fa) (q (ReplayFast.packedGroup 6 0x7621d85490d3214e41ca824d0b72000426684cf045209740e0849302b205b41f18289078a049c1f0830701c203dc03f803d1032209c00e8828807b1e3c45388a9111e22ac09288ad0832062414740318002004c26684c9000616e4018879907a100c6000820900d6000c00984cd09920b54158824d0b720d1409083d104ba06fc36f86f10d3a22ec1954027812a05cc2cb8026802720bc03680870026000c16c804900fa0ebc03380b7017e16e429f859d0062011c01e408780da01f441780030a720b641d780030b722f3403380950002004c4ea84e1017e26ec0e880b5006212a41688465029a020423f82e10b860f4c143820d1e4a1caa03ec06d05be20ba036c0bd00cf20bc0008067002624dc4ea800303560b644ff82df179a0e541d7804300da06341458289082a01f428d841d04f608941a6810c80fb0a2c10684150ada39341a480418082328c395406d93fe346c6f084c480cf02e406080010026000c295806700da01f41018ea70016086c041c1d102a6143203ec001000616e4009819909c2030405c882f00ce01b403a8073035601f4145828704be0f1428e840a80fb20bc0018345000216e400980c10172019c036824d035601ac12e807d0b2212a429e8025072a0b4c070801b0d3203dc22680d7134a208c03fc32100fe0f840ab83d90edd01fe19086590efd01f641780730182019c001825d068a0004009819909c202e40368075087602d416a82fd029a01e403dc08f00aa00a203cc0e10036035c08b406d84523a8c0b34067905e01d403980b90182000c2dc82d700ce00f600182d70002004c49b85b90a7e10742ce851d007a01b41178dd680db09a421c40678a7e167428e8143019e03b202bc0f70a21009613b8289025a37e200dc0570809004e0368095000215cc26584c7000616e403384e1091220bc1a280130b3a01e429f401382b60f04009801b004a016c08583fa80f305c412f406d800215cc26584c7000616e403384e11a36056c37583c080cf0004001857300ce0a5c28e80b480cf00042bb84cb000615cc26385b9105e0d1427080c10dd60f44213825f04520a44278800b03a2016450781df13bd01661b7895880831cac1ae854109e900fe3e1884d105621440c180fd1435009e753802703a100c6006805b0075000e0018001097200c401f84cf099201640368e91041206446d083f707c20c341ca80c305121dc44ff8e25084215242578bcd05b201e403388c50f2e23043e585a70a060604091804080f3231c47787a711d23bec3ea406d800600c401f8059049a000426484cf052e12e4132822900da114c22b852500be126c24882d9090e02d4017c54900e209f42b1876b005e01e446188c5118e03943e54079853218642e580790236390203cc8ed11de23a426087d480e312dc144406d800600c401f805904ca087c00084cf00da067400d815d057601c418580a7029a0b4416c86a680e306740cf826504521dc44ff86e309361be4380859118aa0f9421083c30de901b60018031007e000426684c9099e0a5c22d805f06ca126c03680a70512157405a406d800213844ff84e3038a05b415f828880b3000426684c9099e0a5c036845b00be016422f80b500df09c46fd8289050e08941e1406d833a068418f82430512029c3b8405986ca017c02c845e80bf0e943b8405986d20804143403f800600c414b803f03220004748857713aa017c036843705b201bc73c81551e02104c168814d0ada0162036c03f00023a442bb806c80bf0714006805b00bd019e5f98e40807f00c4001882f05b20b7c01f8bcd0092057c1324049800227540cc8bcd02c6010c02482d10166053402c818d01160274051806880b30a2c14481fb09ba090c23f877080930a5c006810500b6090c15f827e8087016473b801705a100fe00086eb007100c600180010cb600c426784c9007e3a440c88da1061a030c68d89ff1c4a12c4131828b008601241068066807f098c0008031099e196c001807105b20b7c3398079007e029c144829500f609dc25e80b480f70b7c1fd839b076900fe18882db007d01e60018263006201c416c867305be196c00084e105520c343b88d1b13fe01e40c6843f007f010c024803f090a0aca03cc3e1099a133c3b5828900f20b041da4079897201e42a4846f0dc63904380407989c6138405a838105a2110400b8e7680e300c400084cf00a7208441a877b1cae20e2018c00100a624dc4ea800309c2138c0188e91032201b421b852900e2055468d806f05b101c614485c3082501be0c889ff10921312036c4b907c21dec41088371072140c2b840318cb6098c00180310002000c32d805304c627540e1882f05be01b41da4047808e00ec0d2406d8002000c16f82d907360e0416180b504ea01b405b80bf07f604a413b828880db010c2568049054e019e01f85e3090a3052029c6eb0006098c32d80530063080c49a89cb147228ec018847707f9014e00180010ae615dc748826309c216d441784cb098e196c05a829b0f620ed4029405b9c5e27fa029c2dd164a34946908c450ce611a401883fd192d011e02389fe800f0bcc0a640038172030400084e309c2000c0ce805b1d322f3470781c10d32111c228848f02f200e42548007060e3a44010807505aa01a40478f2f01c100fe20083ff007e2d4a021ccc1171e) (ReplayFast.packedGroup 6 0x15b405a8289005215ec04d827708c5008616c84e109c62f34007821f0ee23a2c131400f85be08a41068aa3075e14e4015803105120a542e1843b069e0102006c00305b22f3416f821f15462754007801f00860074006806500b6006c0138062803701945e680010db2346c15f801a803f0e04396401d85b22a8c27080010db2010c168814d003a02fc013808108fe15b409680a30af61ee200ecbcd00021b644ff87710116006e0fb8262801f000c16f8395049a00040d587fd0fe23b1432c40038452138c27080010db2030405e80b900e601d400184c9099a003c169801b04c60a5c03481d708b6013c183808f02ae0384144823d092608ea00dc2d3072a133403a8073017a01ac11484e309c2093400086d903560ebc12e85391d2e124c0b68289024e055c1f087f10cb200843c4400f80061334264807500e602e405e80c1043e08a427184e100021b6416a83d1179a098c03481d70576007c003804f128e0bdc2298060800708a427184e100ea01cc05c80bd018239a4000819900060b4c34c800f04c60a5c03481d7009e12ac51f80130ada19ec01a8156801f0e54114807500e606ac1d7801b0876003c254401b82e60a54144815707c2004643f8c5510d5003e12e8395033208a4035824d08760074012801b01c205fc07b807f0fe1000e4ea8e0f126e066410f822909c6138403a8073017202f406082d50006098c03481d70576007c027894705f60182001c199045201d403980b90182036c1a2825d0b3a0bf40a684ab002601e2000c001001e000c23d81b11c0e012c0cd8227002215dc01c865b06e1003e0008003151238b43b8847b0362381c006800f038a070424784f6801f004400180011c0e00345448e2d0ee2011c68d84e309c2003c011833b076e011c104805280470c5422982cd059e212428f83bb071d003e00080031c5a11ec02381b1044e381c5448771001e004411182430cb620bc4ff8e77009613840cd83d70046124c028859107d636841dc81130221008e001819b000238b423d80470362089c703800d15121dc400780110446090c32d882f07ae132468d84e30096138425c848d01e601c42e18023058e0614017820906f6076a017c05d00e1008e1658849022600ba008c0030002381c0068a891c5a1dc4007847b0362089c111804713fe39dc271801103361c34213853f083a0724011849f08b21324255825104f624141a88bcb032a22540e688b4808f000c0008a8905be38b468d84e308f606c4270819b044e015c26385770ae6011474880470169015e001800108f606c41138a891c5a1dc416c8bcd0446090c7038d1b09c6012c008819b00ae1324213865b00be114c16080f300e2158c1a881da80bf000c0008e07151238b43b8847b0362089c16c8bcd0446090c0cd84e300ae1324213865b1a36012c2708365062a076a02bc00300022a2416c82df1c5a346c2718e07001a11ec4ea893709a212ac196814d05fa10ca026cda10769012604e80a30079011e14d83b4808b132c26384e3084d00f614b83770052038406c824a803b12ac4d28013089a0382009c0c506c5000e001801300021334264801d007a06ac373842a807f13342648426807b000400984cf007a00040018013099200742dc84cd084d007600e80030026000426784e1008a015c01f8e9103220eb46d0830d01de0a2c0268d1b0ee227fc061843b03de118c373838c807f004c00084cf007a00fa010c049004100fe0018013003a16e402280570a720e5400084e1049a133426784b9076600fc145828704be170c0b682e900be114c037854904962f341c98e0d00620f84023889b11861e5c77688c6808f3c8c32c8512807f000c009801d0b72011402b83b30a720e5400084e1049a1324267806705120a542e1843b0a9220843b584b9008e12e401f8e1b1cae1f52023c76f008d019e11480a7031a27dc13e8d1b0ee227fc061843b057e02bc0268071068600a202bc001099a13242dc86e707a101160018013003a06ac2dc8001099a132426784e1007a0f04022828704be05b4174805f00de092c5e682d8808f196472087ba808b000400984cf000606ac01e84e10b72133426483d1008a3a9c13a843a808b000c1a28229041a0004270801d0b72004c26684c9099e0f041e8802b00620a242b6829508760d3c16c8bcd008100c605389ff02ad00ae11481ab061a017415482d91a361dc44ff828908760afc1e18dfb05a100760008013099a132400185b9003a00ac3cc84268057004c001801d0002133c26481ab099a00f4215401d817a0072010c793008a22c200ec00300260004267852b003a392473b8021008e080a010c003002600042678031018202e400e875309c210ec03385b90f3214e403584c900561a64010805680cf0eb46d0828b0512097413b801a80af10ec29c83950766015c145828709de097a02bc31101de093402e807100ae0cea02ec27d0b86103a015c0030876000400984cf00ba36ac03b802b1d220eb41548966805700ac5e6852b07660e0c1bd80e104ee04e4143820d17920d7457584f4809303e4190401d81720304018806b0002004c26780030a5606ac039807505a60ebc01e801d04063a9c023cea30016086c1148082807b1b8c37c87011cae1a7200ec00109c210ec13a84cf003a0a2c12f8355078a049c03483070125))) (q (ReplayFast.packedGroup 5 0x6ac00440058006000436c85b90f2a139402280030b72000436c879509ca00fc0064003801e0e5400980030b6a093400086d900160a1412f82650ab200e42bc83e1000a0eb47984005800616d400780010db2002c12f803900260a142ac857907c20e5412680051c760f2c003865910de1e0c3e2887101f6354c0918130800b000c2da800f00021b64005825f0072004c14285590af20f84132839500221e144348861000a21e2008c00103560042005c0030b6a000436c809900160054131400b8452000c04c800f072a16d400086d902a213942bb80191d22002c02c80108033138426384f0801f000c2da80010db2003c1328263002f026400ac03909c9003e00086d9001e097c04c85b51406093c272851906fd004e001828304ca004c001828304be000436c8039072a17ec2da824d09be13942aa8ee707c221dc70a83af000d004e001828304be003e28e8a028007000c004400d8f0e220c4358e5710fd002600087f2800f21cc3c4888510c600160c380e880070014132800505160a1c0958295031a000c2dc869709ca1364003803305b1001e00185b909ca000436c800504be1a5c143828b02560a540c6824d00d639a405c8075002a03841bb82d501ee08e41ca847d01420032002c003044e087c002800700021b6401b84df05be0b645e6801f179a098c24d81770ee204141c48293010a114470882d0800f000436c85b9068a1a5c272800908fa0b6424b8397002e0064032834b1e0a15b409682be800b000436c8003044e087c06080b900e601d40028263052e02f401b8007001e0c4c16d84df002608f403d80e080270aec24d804d0b59003e1318297017202f4060806b00021b640078e0f047a1144070843d00aa004c0278028801f0e5401b824d0002126c07b800d8f0e0c844354007800600dc00086d9044e087c06080b900e601d40028263017a01ac114824d05aa0ac45e682bb093600f40b78101001a0c4c00382db05a200b42298149022d00363c3886b10fa22040c382e6800b16e412e83450012139423e8005072e113433d83528007000436c84e100063a8c1458287031a04ac00682df05b22f3401d8265031a14e421d825f04e2092c0bb80490ee100360018287051604ac0c684e309c2000436c80bd017201cc03a8265040a097c080823900d2075c17484dd009e003418380f102ad00362718a3f08ea0b4c34c40039546138c27080010db20834114821f00060b645e6800d001e007416283d70036009c18683150081006e00b8e77058a27fc00d401d85be0b645e684e109c6003c00f821f1546000436c801d091a008405f80b71cf2009c053809f014a) (q (ReplayFast.packedGroup 3 0x8d400780088017000400587e8801f16bc12b81870532185433f8645079239fc1bc85350742039c2848e02801b00041ca83a904121ff2005c1b7179a184c34c87f680131fe40b187ec800f0024003800d000a000c00087ff1002002c3fe800f07de1f3a007c395073a03443fc400b8412064421b800a801b000436c85b5002d002e00087ff0fe20e543ba825b0019001e004800b072a0014000865b001e001c0a8800500021ff43ff87ed0eea106c400400f832210dc006c7f10ffe1dd40dc87f880170014001800100160b7c3f9400b9d2e0824000865b0f16052c5398d21192e33ec08a8c44800f00043fa4005800a) (ReplayFast.packedGroup 1 0x2001c3f587f100061dd40c382570532185430885fd001600143ff85af001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22206 : (runProg 6 (evenMask 217) (s22206,get4 s22206 0) p22206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h38 h42 h76 h84 h86 h87 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u72 := (R (R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88) u96 96)
  have u120 := (R (R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88) u96 96)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s22206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1274,(R Z6290 u122 122),Z1274,Z1274⟩,⟨Z2384,(R Z7152 u104 104),Z2384,Z2384⟩,Z3553⟩,⟨⟨(R u65 Z221 65),(R (R Z5388 u38 38) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1536 94),Z6607,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2595 49),(R Z7290 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3861⟩,⟨⟨(R u79 Z550 79),(R Z5810 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1920,Z6760,Z1920,Z1920⟩,⟨Z2972,(R Z7650 u98 98),Z2972,Z2972⟩,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z6098 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2223,(R Z6945 u122 122),Z2223,Z2223⟩,⟨(R u63 Z3237 63),(R Z7819 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R (R Z4935 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1316,(R Z6412 u98 98),Z1316,Z1316⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7190,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3635⟩,⟨⟨Z282,(R Z5555 u38 38),Z282,Z282⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7359 u98 98) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5864,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1989,(R Z6819 u98 98),Z1989,Z1989⟩,⟨(R u127 Z3057 127),(R Z7679 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4484⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6138,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2252,(R Z7006 u116 116),Z2252,Z2252⟩,(R u127 Z3261 127),(R (R Z5016 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5281 u20 20) u38 38) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,(R Z6535 u98 98),Z1383,Z1383⟩,⟨(R u49 Z2518 49),Z7230,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3716⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5712 u36 36) u96 96),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1799,(R Z6700 u122 122),Z1799,Z1799⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7431 u116 116),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z702,Z6011,Z702,Z702⟩,⟨Z2121,Z6884,Z2121,Z2121⟩,⟨(R Z3120 u122 122),(R Z7746 u98 98),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4600 u38 38)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6168 u122 122),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2312,Z7049,Z2312,Z2312⟩,Z3318,(R (R (R Z5064 u20 20) u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5330 u36 36) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6560 u98 98) u116 116),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z7258 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3773⟩,⟨⟨Z459,(R Z5775 u36 36),Z459,Z459⟩,⟨Z1871,Z6726,Z1871,Z1871⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z7488 u122 122),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,(R (R Z4204 u20 20) u84 84)⟩,⟨⟨(R u15 Z737 15),(R Z6063 u98 98),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u42 Z2145 42),(R Z6914 u116 116),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),(R Z7775 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4708⟩,⟨⟨Z1083,Z6219,Z1083,Z1083⟩,⟨Z2348,Z7114,Z2348,Z2348⟩,Z3452,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5212 u20 20) u36 36) u84 84) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1286,(R Z6312 u98 98),Z1286,Z1286⟩,⟨Z2394,(R Z7162 u122 122),Z2394,Z2394⟩,Z3589⟩,⟨⟨(R u65 Z232 65),(R Z5408 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z6618 u116 116),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2632 113),(R Z7297 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3873⟩,⟨⟨(R u79 Z557 79),Z5824,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1959,Z6767,Z1959,Z1959⟩,⟨Z2980,(R Z7657 u116 116),Z2980,Z2980⟩,Z4376⟩,⟨⟨(R u15 Z765 15),Z6106,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2235,(R Z6975 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3249 127),(R (R Z7830 u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4948 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1326 94),Z6458,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2454,(R Z7195 u104 104),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R Z298 u86 86),(R Z5600 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6667,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R Z7387 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,(R (R Z4084 u36 36) u76 76)⟩,⟨⟨(R u79 Z646 79),Z5883,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2027 u104 104),Z6827,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,(R Z7685 u116 116),Z3068,Z3068⟩,Z4512⟩,⟨⟨(R Z888 u20 20),Z6148,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2261,Z7014,Z2261,Z2261⟩,(R u63 Z3267 63),(R (R Z5023 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5287 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1392,(R Z6540 u98 98),Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R Z7235 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3733⟩,⟨⟨(R u1 Z415 1),(R (R Z5721 u38 38) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1812,(R (R Z6708 u116 116) u122 122),Z1812,Z1812⟩,⟨(R u120 Z2782 120),(R (R Z7450 u98 98) u116 116),(R u120 Z2782 120),(R u120 Z2782 120)⟩,(R Z4150 u36 36)⟩,⟨⟨(R u94 Z707 94),(R Z6019 u116 116),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z2130 u106 106),Z6896,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R (R (R Z7753 u98 98) u104 104) u122 122),Z3124,Z3124⟩,(R Z4620 u38 38)⟩,⟨⟨(R Z969 u87 87),Z6184,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2327,(R Z7058 u98 98),Z2327,Z2327⟩,Z3326,(R Z5089 u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5363 u36 36) u86 86) u96 96),Z139,Z139⟩,⟨(R Z1470 u30 30),(R (R Z6566 u98 98) u122 122),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),(R Z7264 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3795⟩,⟨⟨(R u42 Z475 42),(R Z5782 u36 36),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1894 u38 38),Z6736,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z7576,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4216 u20 20) u36 36) u84 84)⟩,⟨⟨(R u79 Z744 79),Z6071,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u42 Z2151 42),Z6920,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3194,(R Z7786 u122 122),Z3194,Z3194⟩,(R (R (R Z4904 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z6232 u122 122),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2354 42),(R Z7128 u98 98),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3462,(R (R (R (R Z5193 u20 20) u84 84) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5235 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,Z6335,Z1292,Z1292⟩,⟨Z2398,(R Z7170 u116 116),Z2398,Z2398⟩,Z3614⟩,⟨⟨(R u65 Z239 65),(R Z5438 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6628 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7333 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3879⟩,⟨⟨Z581,Z5830,Z581,Z581⟩,⟨(R (R Z1972 u98 98) u104 104),Z6784,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u63 Z3024 63),(R Z7664 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4432 u36 36)⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z6118,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z2240,Z6980,Z2240,Z2240⟩,⟨(R u127 Z3253 127),(R (R Z7852 u116 116) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4982 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z6470,Z1341,Z1341⟩,⟨Z2492,(R Z7201 u122 122),Z2492,Z2492⟩,Z3663⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5639,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1765,(R Z6672 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z7413 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z657 79),Z5962,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R Z6847 u98 98) u122 122),(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨Z3087,(R Z7735 u98 98),Z3087,Z3087⟩,(R Z4538 u96 96)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6155,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2285,(R Z7034 u116 116),Z2285,Z2285⟩,(R u63 Z3274 63),(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5309 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R Z6548 u98 98),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R Z7249 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3756⟩,⟨⟨(R u65 Z440 65),(R (R Z5755 u36 36) u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1817,Z6713,Z1817,Z1817⟩,⟨(R Z2804 u86 86),Z7459,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z4168⟩,⟨⟨Z715,Z6031,Z715,Z715⟩,⟨Z2135,Z6904,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7758 u98 98) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4648⟩,⟨⟨Z1038,(R Z6196 u98 98),Z1038,Z1038⟩,⟨Z2331,(R Z7079 u116 116),Z2331,Z2331⟩,Z3375,(R Z5152 u36 36)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5368 u86 86) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u94 Z1480 94),Z6579,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),(R Z7271 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3811⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5792 u38 38),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1900,(R Z6747 u122 122),Z1900,Z1900⟩,⟨(R u113 Z2953 113),(R Z7616 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4230 u20 20) u84 84)⟩,⟨⟨(R u79 Z748 79),Z6083,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2155 42),(R Z6929 u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3203 u30 30),(R Z7797 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4917 u76 76)⟩,⟨⟨Z1238,(R Z6254 u98 98),Z1238,Z1238⟩,⟨(R u42 Z2361 42),(R Z7132 u98 98),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3491,(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5247 u20 20) u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1302,(R Z6348 u122 122),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7179,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3618⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5479 u38 38) u87 87),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6652 u104 104) u122 122),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7340 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3885⟩,⟨⟨Z589,Z5853,Z589,Z589⟩,⟨Z1977,(R Z6790 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z7671 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6131 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2245 42),(R (R Z6994 u98 98) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3257 127),(R (R (R Z5003 u38 38) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1370,(R Z6482 u116 116),Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R Z7220 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3691⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5668 u36 36),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1789 u36 36),(R Z6688 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,Z7426,Z2753,Z2753⟩,(R Z4108 u76 76)⟩,⟨⟨Z669,(R Z5991 u98 98),Z669,Z669⟩,⟨Z2083,(R Z6873 u122 122),Z2083,Z2083⟩,⟨Z3107,(R (R Z7741 u98 98) u104 104),Z3107,Z3107⟩,(R Z4574 u36 36)⟩,⟨⟨Z934,Z6163,Z934,Z934⟩,⟨(R Z2293 u76 76),Z7044,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 (R u120 Z3295 120) 127),(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5315 u86 86) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,(R Z6555 u98 98),Z1407,Z1407⟩,⟨(R u113 Z2534 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3762⟩,⟨⟨(R u65 Z449 65),(R (R Z5760 u36 36) u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6719,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7478 u122 122),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),Z6038,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 Z2141 42),Z6909,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3154 127),(R (R (R Z7767 u98 98) u116 116) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4688⟩,⟨⟨(R (R Z1072 u86 86) u87 87),Z6212,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2343,(R Z7108 u98 98),Z2343,Z2343⟩,Z3433,(R Z5163 u38 38)⟩⟩,⟨⟨⟨Z194,(R (R Z5376 u36 36) u86 86),Z194,Z194⟩,⟨Z1493,Z6587,Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R (R Z7277 u104 104) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3830⟩,⟨⟨(R u15 Z518 15),(R Z5803 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1911,(R Z6754 u98 98),Z1911,Z1911⟩,⟨(R Z2961 u122 122),(R Z7646 u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u79 Z753 79),(R Z6091 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2214,Z6937,Z2214,Z2214⟩,⟨(R Z3224 u122 122),(R Z7807 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩,(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96)⟩,⟨⟨Z1260,Z6278,Z1260,Z1260⟩,⟨Z2377,Z7139,Z2377,Z2377⟩,Z3517,(R (R (R Z5202 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5208 u20 20) u84 84) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1282,(R Z6292 u122 122),Z1282,Z1282⟩,⟨Z2388,(R (R Z7157 u104 104) u122 122),Z2388,Z2388⟩,Z3560⟩,⟨⟨(R u65 Z225 65),(R (R Z5389 u38 38) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1545 94),Z6608,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2597 49),(R (R Z7291 u116 116) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3863⟩,⟨⟨(R u79 Z551 79),(R Z5812 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1922,(R Z6761 u116 116),Z1922,Z1922⟩,⟨(R u42 Z2977 42),(R (R Z7651 u98 98) u122 122),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z6099 u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2224,(R Z6972 u98 98),Z2224,Z2224⟩,⟨(R u63 Z3242 63),(R (R Z7822 u104 104) u122 122),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1319 94),(R Z6446 u122 122),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7192 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3639⟩,⟨⟨(R u72 Z284 72),(R Z5558 u38 38),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6662 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z7361 u98 98) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z622 15),Z5865,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2015,Z6820,Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z7680,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4492⟩,⟨⟨Z864,Z6139,Z864,Z864⟩,⟨(R u42 Z2254 42),Z7007,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u127 Z3263 127),(R (R Z5017 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5283 u20 20) u38 38) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,(R Z6536 u98 98),Z1388,Z1388⟩,⟨(R u49 Z2521 49),(R Z7231 u104 104),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3718⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z5713 u36 36) u96 96),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1800,(R Z6702 u116 116),Z1800,Z1800⟩,⟨(R Z2778 u38 38),Z7432,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u94 Z703 94),Z6012,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2122,Z6886,Z2122,Z2122⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7747 u98 98) u122 122),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4604 u38 38)⟩,⟨⟨(R (R Z965 u84 84) u87 87),Z6170,(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2318,(R Z7050 u116 116),Z2318,Z2318⟩,Z3320,(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5336 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6562 u98 98),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2540 113),Z7261,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3774⟩,⟨⟨Z471,(R Z5777 u36 36),Z471,Z471⟩,⟨Z1885,(R Z6728 u116 116),Z1885,Z1885⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7569,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,(R (R (R Z4210 u20 20) u84 84) u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z6064 u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u42 Z2146 42),Z6915,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3166 127),(R Z7776 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4714⟩,⟨⟨Z1086,(R Z6222 u116 116),Z1086,Z1086⟩,⟨(R u42 Z2349 42),(R Z7115 u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3456,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1287,Z6328,Z1287,Z1287⟩,⟨(R Z2395 u106 106),(R Z7166 u122 122),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3591⟩,⟨⟨(R u65 Z233 65),(R Z5410 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z6623,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2633 113),Z7298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3874⟩,⟨⟨(R Z562 u76 76),Z5826,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1960,Z6777,Z1960,Z1960⟩,⟨(R u42 Z2981 42),Z7658,(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4400⟩,⟨⟨(R u15 Z768 15),Z6108,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2236,Z6976,Z2236,Z2236⟩,⟨(R u127 Z3250 127),(R Z7836 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5264 u20 20) u84 84) u96 96),Z35,Z35⟩,⟨Z1328,Z6462,Z1328,Z1328⟩,⟨Z2475,Z7197,Z2475,Z2475⟩,Z3645⟩,⟨⟨Z300,(R Z5603 u96 96),Z300,Z300⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z7390,(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z5915 u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2028 u104 104),(R Z6828 u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R (R Z7686 u116 116) u122 122),Z3071,Z3071⟩,(R (R Z4514 u36 36) u96 96)⟩,⟨⟨Z889,Z6151,Z889,Z889⟩,⟨Z2273,(R (R Z7019 u104 104) u116 116),Z2273,Z2273⟩,(R u63 Z3268 63),(R (R Z5025 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5288 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,(R (R Z6544 u98 98) u104 104),Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z7236,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3735⟩,⟨⟨(R u1 Z426 1),(R (R Z5723 u38 38) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1813,(R Z6710 u122 122),Z1813,Z1813⟩,⟨(R u120 Z2790 120),(R Z7451 u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩,(R Z4152 u36 36)⟩,⟨⟨(R u94 Z709 94),(R Z6026 u122 122),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2131 u106 106),Z6899,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3125 63),(R Z7754 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4628⟩,⟨⟨Z1023,Z6186,Z1023,Z1023⟩,⟨Z2328,Z7062,Z2328,Z2328⟩,Z3352,(R (R Z5138 u36 36) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5364 u38 38) u86 86) u96 96),Z141,Z141⟩,⟨(R Z1471 u30 30),(R (R Z6567 u98 98) u122 122),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),(R Z7265 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3799⟩,⟨⟨(R Z506 u76 76),(R Z5784 u36 36),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1896 u38 38),(R Z6738 u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7596 u98 98) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R (R Z4218 u20 20) u38 38) u84 84)⟩,⟨⟨(R u79 Z745 79),Z6079,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u42 Z2152 42),(R Z6922 u98 98),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3198,Z7792,Z3198,Z3198⟩,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R Z1154 u24 24),Z6234,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2355 42),(R Z7129 u98 98),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3465,(R (R (R Z5194 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1296,Z6336,Z1296,Z1296⟩,⟨(R Z2399 u106 106),(R (R Z7171 u116 116) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3615⟩,⟨⟨Z244,(R Z5439 u87 87),Z244,Z244⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),Z7334,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3880⟩,⟨⟨Z585,Z5831,Z585,Z585⟩,⟨(R (R Z1973 u98 98) u104 104),Z6785,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u63 Z3025 63),Z7665,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4436 u38 38)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6120,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2241,(R Z6981 u122 122),Z2241,Z2241⟩,(R u127 Z3254 127),(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,Z6474,Z1343,Z1343⟩,⟨Z2493,(R Z7217 u98 98),Z2493,Z2493⟩,Z3665⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5643,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1782,Z6675,Z1782,Z1782⟩,⟨(R u113 Z2743 113),(R Z7420 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z658 79),Z5964,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R (R Z2053 u8 8) u36 36) u38 38) u56 56),Z6854,(R (R (R (R Z2053 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2053 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z3091,(R Z7737 u98 98),Z3091,Z3091⟩,(R (R Z4556 u36 36) u38 38)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6156,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7036 u122 122),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3291 127),(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5312 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z6551 u98 98),Z1401,Z1401⟩,⟨(R u113 Z2531 113),(R (R Z7250 u98 98) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3758⟩,⟨⟨(R u65 Z441 65),(R (R Z5756 u36 36) u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1853,Z6714,Z1853,Z1853⟩,⟨Z2806,(R Z7465 u116 116),Z2806,Z2806⟩,Z4172⟩,⟨⟨(R u94 Z716 94),Z6032,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u42 Z2138 42),Z6905,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3151 127),(R (R Z7762 u98 98) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4678⟩,⟨⟨Z1049,Z6198,Z1049,Z1049⟩,⟨Z2338,Z7080,Z2338,Z2338⟩,Z3378,(R Z5153 u36 36)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5369 u86 86) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u94 Z1481 94),Z6580,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2548 49),(R Z7274 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3813⟩,⟨⟨(R Z510 u106 106),(R Z5794 u38 38),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1901,Z6748,Z1901,Z1901⟩,⟨(R u113 Z2955 113),(R (R Z7631 u116 116) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4232 u20 20) u84 84)⟩,⟨⟨(R u79 Z749 79),Z6084,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2156 42),Z6930,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u94 Z3212 94),(R (R Z7802 u104 104) u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4920 u76 76)⟩,⟨⟨Z1247,(R Z6255 u98 98),Z1247,Z1247⟩,⟨Z2364,(R Z7133 u98 98),Z2364,Z2364⟩,Z3495,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5248 u20 20) u36 36) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1303,Z6402,Z1303,Z1303⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7181 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3620⟩,⟨⟨(R Z272 u38 38),(R (R Z5532 u36 36) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1629 u30 30),Z6655,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),Z7341,(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,(R Z4052 u76 76)⟩,⟨⟨Z590,Z5855,Z590,Z590⟩,⟨Z1978,Z6791,Z1978,Z1978⟩,⟨(R u127 Z3050 127),Z7673,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4468⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6132 u98 98),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u42 Z2246 42),(R (R Z6998 u98 98) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u127 Z3258 127),(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5277 u20 20) u38 38) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1371,(R Z6490 u122 122),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R Z7224 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3694⟩,⟨⟨(R u72 Z390 72),(R Z5678 u38 38),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1796,(R Z6691 u116 116),Z1796,Z1796⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7427 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,(R Z4114 u76 76)⟩,⟨⟨Z671,(R Z5992 u98 98),Z671,Z671⟩,⟨(R u42 Z2084 42),Z6876,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3116,(R Z7742 u98 98),Z3116,Z3116⟩,(R Z4576 u36 36)⟩,⟨⟨Z937,Z6164,Z937,Z937⟩,⟨(R (R Z2294 u76 76) u106 106),Z7045,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3296 127),(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5316 u86 86) u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,(R Z6556 u98 98),Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R Z7255 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3763⟩,⟨⟨(R u65 Z450 65),(R Z5763 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6721 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z7481,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,(R (R (R Z4191 u20 20) u84 84) u86 86)⟩,⟨⟨(R u15 Z730 15),Z6040,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u42 Z2142 42),(R Z6910 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3162 127),(R (R Z7768 u98 98) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4692⟩,⟨⟨(R Z1074 u86 86),Z6214,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2344,Z7109,Z2344,Z2344⟩,Z3434,(R Z5164 u38 38)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5382 u38 38) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1499,(R Z6590 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2574 113),Z7279,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3854⟩,⟨⟨(R u15 Z519 15),(R Z5805 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1912,Z6755,Z1912,Z1912⟩,⟨Z2966,(R Z7647 u98 98),Z2966,Z2966⟩,(R (R Z4240 u20 20) u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z6092 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2217,(R Z6939 u104 104),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R Z7811 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84)⟩,⟨⟨Z1262,(R Z6282 u116 116),Z1262,Z1262⟩,⟨Z2378,(R Z7144 u122 122),Z2378,Z2378⟩,Z3531,(R (R (R Z5203 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5209 u20 20) u84 84) u87 87),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1283,(R Z6310 u98 98),Z1283,Z1283⟩,⟨Z2389,Z7158,Z2389,Z2389⟩,Z3561⟩,⟨⟨(R u65 Z226 65),(R Z5404 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z6611,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7292 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3866⟩,⟨⟨(R u79 Z555 79),(R Z5816 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1923,Z6762,Z1923,Z1923⟩,⟨Z2978,Z7652,Z2978,Z2978⟩,(R Z4259 u86 86)⟩,⟨⟨(R u15 Z762 15),Z6102,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2225,Z6973,Z2225,Z2225⟩,⟨(R u63 Z3247 63),(R (R Z7826 u104 104) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R (R Z4942 u36 36) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1320 94),(R Z6448 u122 122),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7193,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3641⟩,⟨⟨(R u72 Z286 72),Z5577,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6663 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z7368,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u15 Z634 15),Z5868,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2024 u104 104),Z6824,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7681 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4496⟩,⟨⟨(R Z885 u20 20),Z6146,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u42 Z2255 42),Z7010,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3264,(R (R Z5019 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,(R Z6538 u98 98),Z1389,Z1389⟩,⟨(R u49 Z2524 49),Z7233,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩,⟨⟨Z406,(R (R Z5715 u36 36) u96 96),Z406,Z406⟩,⟨Z1801,(R (R Z6706 u116 116) u122 122),Z1801,Z1801⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7433 u122 122),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z4140⟩,⟨⟨Z704,Z6015,Z704,Z704⟩,⟨Z2125,Z6889,Z2125,Z2125⟩,⟨(R Z3122 u116 116),(R (R Z7748 u98 98) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4608 u38 38)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6174,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2319,Z7051,Z2319,Z2319⟩,Z3322,(R (R Z5077 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5343 u38 38) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6563 u98 98),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2541,(R Z7262 u116 116),Z2541,Z2541⟩,Z3793⟩,⟨⟨(R u42 Z472 42),(R Z5779 u36 36),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1892 u38 38),Z6729,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u120 (R (R Z2906 u104 104) u116 116) 120),Z7573,(R u120 (R (R Z2906 u104 104) u116 116) 120),(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩,(R (R (R Z4212 u20 20) u84 84) u96 96)⟩,⟨⟨(R u79 Z742 79),Z6067,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z2148 42),(R Z6916 u122 122),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3175,(R Z7780 u104 104),Z3175,Z3175⟩,Z4720⟩,⟨⟨Z1095,(R Z6230 u122 122),Z1095,Z1095⟩,⟨Z2351,Z7116,Z2351,Z2351⟩,Z3458,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5226 u20 20) u38 38) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1288,Z6330,Z1288,Z1288⟩,⟨(R Z2396 u106 106),(R Z7167 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3595⟩,⟨⟨(R u65 Z237 65),(R Z5413 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6624,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7304 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3875⟩,⟨⟨Z579,Z5827,Z579,Z579⟩,⟨Z1970,Z6781,Z1970,Z1970⟩,⟨(R u42 Z2984 42),(R Z7659 u122 122),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4420⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z6110,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z2237,Z6977,Z2237,Z2237⟩,⟨(R u127 Z3251 127),(R Z7839 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4962 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1331 94),Z6464,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2477,(R Z7199 u116 116),Z2477,Z2477⟩,Z3649⟩,⟨⟨(R u15 Z320 15),(R Z5604 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6669 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7395 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R u79 Z648 79),(R Z5943 u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2029,(R Z6842 u98 98),Z2029,Z2029⟩,⟨Z3085,(R Z7687 u122 122),Z3085,Z3085⟩,(R (R Z4516 u36 36) u96 96)⟩,⟨⟨Z910,Z6152,Z910,Z910⟩,⟨Z2274,(R Z7020 u104 104),Z2274,Z2274⟩,(R u63 Z3270 63),(R (R Z5027 u38 38) u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5303 u20 20) u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1394,(R Z6546 u98 98),Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R Z7237 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3739⟩,⟨⟨(R u65 Z434 65),(R Z5738 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1814,(R Z6711 u122 122),Z1814,Z1814⟩,⟨(R u120 Z2791 120),(R (R Z7452 u98 98) u122 122),(R u120 Z2791 120),(R u120 Z2791 120)⟩,(R Z4156 u38 38)⟩,⟨⟨Z710,(R Z6027 u122 122),Z710,Z710⟩,⟨(R Z2133 u106 106),Z6901,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7755 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4632⟩,⟨⟨Z1025,(R Z6194 u98 98),Z1025,Z1025⟩,⟨Z2329,(R Z7067 u122 122),Z2329,Z2329⟩,Z3357,(R Z5144 u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5365 u86 86) u96 96),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u94 Z1478 94),(R (R Z6568 u98 98) u122 122),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2545 49),(R Z7269 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3800⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5785 u36 36),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1897,Z6742,Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z7597,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R (R Z4220 u20 20) u38 38) u84 84)⟩,⟨⟨(R u79 Z746 79),Z6080,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u42 Z2153 42),Z6923,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3200 u30 30),(R Z7793 u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R (R Z4911 u36 36) u76 76)⟩,⟨⟨Z1235,Z6242,Z1235,Z1235⟩,⟨Z2358,(R (R Z7130 u98 98) u104 104),Z2358,Z2358⟩,Z3488,(R (R (R Z5195 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5237 u20 20) u36 36) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1297,(R Z6338 u116 116),Z1297,Z1297⟩,⟨(R Z2400 u106 106),Z7176,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3616⟩,⟨⟨Z247,(R (R (R Z5464 u36 36) u38 38) u87 87),Z247,Z247⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6642 u104 104) u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7335,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3881⟩,⟨⟨Z587,Z5833,Z587,Z587⟩,⟨(R Z1975 u98 98),(R Z6786 u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u63 Z3037 63),(R Z7668 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4440⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6124,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2242,(R Z6992 u98 98),Z2242,Z2242⟩,(R u127 Z3255 127),(R Z4998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1364,Z6476,Z1364,Z1364⟩,⟨(R Z2504 u104 104),Z7218,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3689⟩,⟨⟨(R u79 Z344 79),(R (R Z5663 u36 36) u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1786 u36 36),(R Z6679 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),(R Z7424 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z659 79),Z5982,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),Z6861,(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨Z3094,(R Z7739 u98 98),Z3094,Z3094⟩,(R Z4568 u36 36)⟩,⟨⟨(R Z915 u86 86),(R Z6158 u116 116),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z2291 u76 76) u106 106),Z7038,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 (R u120 Z3292 120) 127),(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5313 u86 86) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R Z6552 u98 98),Z1404,Z1404⟩,⟨(R u113 Z2532 113),(R Z7251 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3759⟩,⟨⟨(R u65 Z446 65),(R (R Z5757 u36 36) u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6715,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R (R Z7471 u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4176⟩,⟨⟨(R u94 Z717 94),Z6034,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u42 Z2139 42),(R Z6907 u98 98),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3152 127),(R (R Z7765 u98 98) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4680⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z6202,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2341,(R Z7097 u98 98),Z2341,Z2341⟩,Z3380,(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5371 u86 86) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u94 Z1482 94),Z6583,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3816⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5795 u38 38),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1905,Z6749,Z1905,Z1905⟩,⟨(R u113 Z2956 113),(R Z7643 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4234 u20 20) u84 84)⟩,⟨⟨(R u79 Z750 79),Z6087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,⟨(R u94 Z3218 94),Z7803,(R u94 Z3218 94),(R u94 Z3218 94)⟩,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86)⟩,⟨⟨Z1257,(R Z6256 u98 98),Z1257,Z1257⟩,⟨(R u42 Z2367 42),(R (R Z7134 u98 98) u116 116),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3496,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5250 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1308,(R Z6410 u98 98),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7185 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3632⟩,⟨⟨(R u72 Z275 72),(R (R Z5533 u38 38) u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6656,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z7342 u122 122),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨Z591,Z5856,Z591,Z591⟩,⟨Z1980,Z6806,Z1980,Z1980⟩,⟨(R u127 Z3051 127),(R Z7677 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4476 u36 36)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6135,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2248,(R Z6999 u98 98),Z2248,Z2248⟩,(R u127 Z3259 127),(R (R (R Z5012 u36 36) u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5279 u20 20) u38 38) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,(R Z6492 u122 122),Z1375,Z1375⟩,⟨(R u49 Z2514 49),(R Z7228 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3696⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1797,Z6695,Z1797,Z1797⟩,⟨(R Z2775 u56 56),Z7428,(R Z2775 u56 56),(R Z2775 u56 56)⟩,(R Z4116 u76 76)⟩,⟨⟨(R Z694 u30 30),Z5994,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u42 Z2086 42),(R Z6881 u116 116),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7743 u98 98),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,(R Z4584 u36 36)⟩,⟨⟨(R Z940 u20 20),(R Z6166 u122 122),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2295,(R Z7046 u104 104),Z2295,Z2295⟩,(R u127 (R u120 Z3298 120) 127),(R (R (R Z5062 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5327 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1424,(R (R Z6558 u98 98) u116 116),Z1424,Z1424⟩,⟨(R u113 Z2536 113),(R (R Z7256 u98 98) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3764⟩,⟨⟨(R u65 Z452 65),(R Z5764 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6722,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),(R Z7486 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R (R Z4196 u20 20) u84 84) u87 87)⟩,⟨⟨(R u15 Z731 15),Z6044,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 Z2143 42),Z6911,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3163 127),Z7770,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4694⟩,⟨⟨(R Z1075 u87 87),Z6215,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,Z3437,Z5167⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5384 u38 38) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1532 94),Z6595,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),Z7285,(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3858⟩,⟨⟨(R u15 Z525 15),(R Z5806 u38 38),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1918,Z6756,Z1918,Z1918⟩,⟨(R u42 Z2968 42),(R Z7648 u98 98),(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u79 Z755 79),Z6095,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2218,Z6941,Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R Z7814 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84)⟩,⟨⟨Z1265,(R Z6284 u116 116),Z1265,Z1265⟩,⟨Z2382,Z7146,Z2382,Z2382⟩,Z3536,(R (R (R Z5204 u20 20) u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5210 u20 20) u84 84) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1285,(R Z6311 u98 98),Z1285,Z1285⟩,⟨Z2390,Z7159,Z2390,Z2390⟩,Z3575⟩,⟨⟨(R u65 Z227 65),(R Z5406 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z6615,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2610 49),Z7295,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3868⟩,⟨⟨(R u79 Z556 79),Z5823,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1958,(R Z6763 u122 122),Z1958,Z1958⟩,⟨(R u42 Z2979 42),Z7655,(R u42 Z2979 42),(R u42 Z2979 42)⟩,(R Z4267 u86 86)⟩,⟨⟨(R u15 Z764 15),Z6104,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2230,Z6974,Z2230,Z2230⟩,⟨(R u127 Z3248 127),(R (R Z7829 u104 104) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R (R Z4943 u38 38) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1325 94),(R Z6454 u98 98),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7194,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3642⟩,⟨⟨(R u72 Z288 72),(R Z5587 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6664 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7381 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,(R (R Z4082 u36 36) u76 76)⟩,⟨⟨(R u79 Z645 79),Z5871,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2025 u104 104),(R Z6826 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7684 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4500⟩,⟨⟨(R Z887 u20 20),Z6147,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u42 Z2258 42),(R Z7013 u116 116),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u63 Z3265 63),(R (R Z5020 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5286 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1390,(R Z6539 u98 98),Z1390,Z1390⟩,⟨(R u113 Z2525 113),Z7234,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3722⟩,⟨⟨(R u1 Z414 1),(R (R Z5716 u36 36) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1808,(R (R Z6707 u116 116) u122 122),Z1808,Z1808⟩,⟨(R u120 Z2781 120),(R Z7444 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z4144⟩,⟨⟨(R u94 Z705 94),(R Z6018 u116 116),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2128,(R Z6891 u98 98),Z2128,Z2128⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7752 u98 98) u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4616 u38 38)⟩,⟨⟨(R Z967 u84 84),Z6182,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2326,Z7056,Z2326,Z2326⟩,Z3325,(R (R Z5079 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5352 u86 86) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1447,(R Z6564 u98 98),Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z7263,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3794⟩,⟨⟨Z473,(R Z5781 u36 36),Z473,Z473⟩,⟨(R Z1893 u38 38),Z6731,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R Z7575 u116 116),Z2912,Z2912⟩,(R (R (R Z4214 u20 20) u36 36) u84 84)⟩,⟨⟨(R u79 Z743 79),Z6068,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u42 Z2150 42),Z6917,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3177,(R (R Z7781 u104 104) u122 122),Z3177,Z3177⟩,Z4732⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R Z6231 u122 122),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2352,(R Z7117 u122 122),Z2352,Z2352⟩,Z3460,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5233 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1290,Z6334,Z1290,Z1290⟩,⟨(R Z2397 u106 106),(R Z7169 u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3613⟩,⟨⟨(R u65 Z238 65),(R (R Z5432 u87 87) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6625 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z7305,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3878⟩,⟨⟨Z580,Z5828,Z580,Z580⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6783 u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z3018,Z7662,Z3018,Z3018⟩,Z4424⟩,⟨⟨(R u79 Z788 79),Z6112,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2238,(R Z6979 u116 116),Z2238,Z2238⟩,⟨(R u127 Z3252 127),(R (R Z7841 u116 116) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1338 u122 122),(R Z6466 u104 104),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2479,Z7200,Z2479,Z2479⟩,Z3661⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5623 u38 38),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6670 u122 122),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z7411,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u79 Z656 79),Z5955,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R Z6846 u98 98),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z3086,(R (R Z7734 u98 98) u104 104),Z3086,Z3086⟩,(R (R Z4520 u38 38) u96 96)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6154,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2276,Z7029,Z2276,Z2276⟩,(R u63 Z3271 63),(R Z5042 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5308 u20 20) u84 84),Z88,Z88⟩,⟨Z1398,(R Z6547 u98 98),Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R Z7248 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3741⟩,⟨⟨(R u65 Z437 65),(R (R Z5753 u36 36) u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1815,(R Z6712 u122 122),Z1815,Z1815⟩,⟨(R u120 Z2793 120),(R Z7458 u116 116),(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z4160⟩,⟨⟨(R u94 Z714 94),Z6030,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2134 u106 106),Z6902,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z7756 u98 98) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4636⟩,⟨⟨Z1031,(R Z6195 u98 98),Z1031,Z1031⟩,⟨Z2330,Z7070,Z2330,Z2330⟩,Z3359,(R (R Z5148 u36 36) u38 38)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z5367 u86 86) u96 96),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u94 Z1479 94),Z6571,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),Z7270,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3810⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5788 u36 36),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1899,Z6746,Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R Z7612 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4224 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),Z6082,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z2154 42),Z6924,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3201 u30 30),(R Z7794 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4916 u76 76)⟩,⟨⟨Z1236,Z6246,Z1236,Z1236⟩,⟨(R u42 Z2360 42),(R Z7131 u98 98),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3489,(R (R (R Z5196 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5245 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1298,(R Z6346 u122 122),Z1298,Z1298⟩,⟨Z2401,(R Z7178 u98 98),Z2401,Z2401⟩,Z3617⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5465 u36 36) u87 87),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6649 u104 104) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),Z7338,(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,Z3882⟩,⟨⟨Z588,Z5834,Z588,Z588⟩,⟨(R (R Z1976 u98 98) u104 104),Z6789,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7670 u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4452⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6130 u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2243 42),(R Z6993 u98 98),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u127 Z3256 127),(R (R (R Z5002 u36 36) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5275 u20 20) u36 36) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1366,Z6478,Z1366,Z1366⟩,⟨(R Z2505 u104 104),Z7219,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3690⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5664 u36 36),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1788 u36 36),Z6683,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z7425,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5990 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z2056 u8 8) u36 36) u38 38) u56 56),(R Z6867 u104 104),(R (R (R (R Z2056 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2056 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z3096,(R (R Z7740 u98 98) u122 122),Z3096,Z3096⟩,(R Z4572 u36 36)⟩,⟨⟨Z917,(R Z6160 u116 116),Z917,Z917⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7043 u98 98),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3293 127),(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5314 u86 86) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1406,(R Z6554 u98 98),Z1406,Z1406⟩,⟨(R u113 Z2533 113),(R Z7253 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3760⟩,⟨⟨(R u65 Z447 65),(R (R Z5759 u36 36) u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6716,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7472 u104 104),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z4188⟩,⟨⟨Z719,Z6036,Z719,Z719⟩,⟨(R u42 Z2140 42),Z6908,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3153 127),(R (R Z7766 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4686⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z6210,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2342,(R Z7104 u116 116),Z2342,Z2342⟩,Z3432,(R Z5160 u38 38)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5373 u36 36) u38 38) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 Z1483 94),Z6584,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2550 49),(R Z7276 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3817⟩,⟨⟨Z512,(R Z5802 u38 38),Z512,Z512⟩,⟨Z1906,Z6752,Z1906,Z1906⟩,⟨(R u113 Z2958 113),(R Z7644 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R u79 Z751 79),(R Z6090 u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2212,(R Z6936 u98 98),Z2212,Z2212⟩,⟨(R u94 Z3223 94),Z7804,(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R (R (R Z4924 u20 20) u76 76) u84 84)⟩,⟨⟨Z1259,Z6272,Z1259,Z1259⟩,⟨Z2376,(R (R Z7136 u98 98) u122 122),Z2376,Z2376⟩,Z3498,(R (R (R Z5200 u20 20) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5253 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1315 94),(R Z6411 u98 98),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7186,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3633⟩,⟨⟨(R u72 Z277 72),(R Z5549 u36 36),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1659,Z6659,Z1659,Z1659⟩,⟨Z2700,(R Z7356 u98 98),Z2700,Z2700⟩,(R (R (R Z4056 u20 20) u76 76) u84 84)⟩,⟨⟨Z618,Z5858,Z618,Z618⟩,⟨Z1983,Z6816,Z1983,Z1983⟩,⟨(R u127 Z3056 127),Z7678,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4480 u38 38)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2249,(R Z7002 u104 104),Z2249,Z2249⟩,(R u127 Z3260 127),(R (R Z5015 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5280 u20 20) u38 38) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1377,(R Z6534 u98 98),Z1377,Z1377⟩,⟨(R u49 Z2515 49),Z7229,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3697⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z5709 u36 36) u96 96),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1798,(R Z6698 u122 122),Z1798,Z1798⟩,⟨(R (R Z2776 u38 38) u56 56),Z7429,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z695 u30 30),Z6007,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2109,(R Z6883 u122 122),Z2109,Z2109⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7744 u98 98),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4592 u38 38)⟩,⟨⟨(R Z941 u20 20),(R Z6167 u122 122),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2300,Z7047,Z2300,Z2300⟩,Z3317,(R (R (R Z5063 u20 20) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5328 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z6559 u98 98) u116 116),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z7257,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3765⟩,⟨⟨Z455,(R Z5774 u36 36),Z455,Z455⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z6724 u104 104),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R (R Z7487 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4202 u20 20) u84 84)⟩,⟨⟨(R u15 Z734 15),(R Z6062 u98 98),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u42 Z2144 42),Z6912,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3164 127),Z7774,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4696⟩,⟨⟨Z1082,Z6218,Z1082,Z1082⟩,⟨Z2347,Z7113,Z2347,Z2347⟩,Z3451,Z5168⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5386 u38 38) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1533 94),(R Z6600 u122 122),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,(R Z7287 u116 116),Z2594,Z2594⟩,Z3860⟩,⟨⟨(R u15 Z531 15),(R Z5807 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1919,(R Z6757 u104 104),Z1919,Z1919⟩,⟨(R u42 Z2971 42),(R (R Z7649 u98 98) u116 116),(R u42 Z2971 42),(R u42 Z2971 42)⟩,(R (R Z4248 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),Z6096,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2219,(R Z6943 u116 116),Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R Z7815 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R (R Z4933 u20 20) u76 76) u84 84)⟩,⟨⟨Z1267,Z6286,Z1267,Z1267⟩,⟨Z2383,(R Z7151 u122 122),Z2383,Z2383⟩,Z3543,(R (R (R Z5206 u20 20) u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22206 ok22206)
