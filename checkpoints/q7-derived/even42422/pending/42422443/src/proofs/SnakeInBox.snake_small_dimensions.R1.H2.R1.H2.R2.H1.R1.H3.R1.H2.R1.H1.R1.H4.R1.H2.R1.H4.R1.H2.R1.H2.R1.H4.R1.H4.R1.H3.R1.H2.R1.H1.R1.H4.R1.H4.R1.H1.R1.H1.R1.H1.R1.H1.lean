import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s32790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 7305793435686459179020) (lf 57349)) (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 61028197556295) (lf 105558753935404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 105014366961700) (lf 16040943791) (lf 16040943791))) (node (node (lf 9739988966106397196292) (lf 3195235) (lf 9003056033251550101540) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 119856431841296) (lf 100617059377319) (lf 100617059377319)) (node (lf 9076798001593970114710) (lf 9150666026733141884986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 14765514844) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 15570108496) (lf 13892706439)) (node (lf 1466533) (lf 8265069170114444247064) (lf 1466533) (lf 1466533)) (node (lf 106390194929471084095471648) (lf 8855419057754612645974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980549869) (lf 1044943978019749958) (lf 16980549869) (lf 16980549869))) (node (node (lf 14429642899) (lf 119859854393388) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320504) (lf 100066832859180) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15503777959) (lf 882782499154460684) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 8560027915313891016712) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3162439) (lf 9932767252) (lf 1204363)) (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 1135024762163740716) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 14966636582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1006739467) (lf 3408241) (lf 97867943788586) (lf 1006739467)) (node (lf 127554691580068) (lf 702645107706527768) (lf 127554691580068) (lf 127554691580068)) (node (lf 104576584825608357357961242) (lf 8855446067257749012544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 1004413779524010034) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87970662170760) (lf 1135014318682636312) (lf 990899676335603768) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 11275567132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 860268901815189512) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 1062972121162809418) (lf 2105535) (lf 2105535))) (node (node (lf 88520954912905) (lf 981891932828155950) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940565910645915652) (lf 1080963977402253366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241449) (lf 1004393986301149204) (lf 15638241449) (lf 15638241449)) (node (lf 3424537) (lf 9127460872) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 990873288056635412) (lf 4630814725)) (node (lf 15100813469) (lf 8264843985735028801552) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222074355730) (lf 7600923349557583544374) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 127555295051826) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 1116985076766146584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057755) (lf 16643981396) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 115461539381304) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 100066833752118) (lf 9003002007648207601732) (lf 7748434236364146507923)) (node (lf 1405189058732695576) (lf 100066027552796) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7047258149) (lf 1004410478170505224) (lf 7047258149) (lf 7047258149)) (node (lf 8658034785) (lf 1099000918718709842) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 14631108698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 122605479264276) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 990866690986868744) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 129753378816036) (lf 4764852231)) (node (lf 1351717) (lf 1134986279256424464) (lf 1351717) (lf 1351717)) (node (lf 64327672045589) (lf 8265105215404137693238) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 1826872) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 878287698908119056) (lf 120959433146436) (lf 1171471)) (node (lf 855780147877691534) (lf 8264979098121896673304) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1135030266232520860) (lf 138555109113976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619436) (lf 1044942878508122180) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537312389) (lf 131954482937968) (lf 1099008059235991632) (lf 10537312389)) (node (lf 2072763) (lf 119857237147676) (lf 2072763) (lf 2072763)) (node (lf 15369543845) (lf 1062954524547579912) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 630578718380752904) (lf 3162371) (lf 3162371))) (node (node (lf 10805813397) (lf 14362894422) (lf 10805813397) (lf 10805813397)) (node (lf 12175256455500754599946) (lf 1117015864165466208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 11006369828) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457327) (lf 747674507715854348) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 9003074034455920082956) (lf 90119)) (node (lf 1319063) (lf 123158389325908) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 1135012667535654956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1004418176631062564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1188963496839159812) (lf 3342691) (lf 11140530214) (lf 1188963496839159812)) (node (lf 127005875314855) (lf 138548129792016) (lf 127005875314855) (lf 127005875314855)) (node (lf 2040023) (lf 119859653066816) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 15570108511) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 127557442535506) (lf 9346855575561)) (node (lf 16443138213) (lf 1080947480969510936) (lf 16443138213) (lf 16443138213)) (node (lf 17248821409) (lf 9150593986731289870426) (lf 17248821409) (lf 17248821409)) (node (lf 1056891) (lf 1062972120894373958) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 123158389325868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 565315) (lf 11274977324) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 909832137485139980) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 747672308692598792) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3293511) (lf 129752305074196) (lf 1597587)) (node (lf 2214830097) (lf 6715299469142098378768) (lf 2214830097) (lf 2214830097)) (node (lf 12396716473473078771728) (lf 8043618181331607306286) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663525096) (lf 1004411579695415334) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2885902347) (lf 3539313) (lf 111062083518506) (lf 2885902347)) (node (lf 127554691563656) (lf 85772107743256) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510733439131) (lf 9298276011418640646208) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130793) (lf 1004418177570586674) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422724115) (lf 878304192388087836) (lf 127550328799288) (lf 3422724115)) (node (lf 135801968418967) (lf 1080956280015552540) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892547) (lf 1004392885984198664) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 122610311200848) (lf 2056383) (lf 2056383))) (node (node (lf 720660063086346376) (lf 878304194132918326) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630279) (lf 927843789094633530) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 860285395295158292) (lf 16712016041) (lf 16712016041)) (node (lf 3391773) (lf 129751499767816) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 91270471270436) (lf 13221568645)) (node (lf 12953329809) (lf 11275468816) (lf 12953329809) (lf 12953329809)) (node (lf 981902380672499858) (lf 9298023804341949300790) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 3391869) (lf 13288128568) (lf 24740957921293)) (node (lf 59926403915789) (lf 864774695634173976) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 131955757547606) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 129749620613176) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 107215269986368) (lf 1098987168514834502) (lf 15944596496389)) (node (lf 67623924883483) (lf 102265050841116) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564549) (lf 909832137216704520) (lf 7852564549) (lf 7852564549)) (node (lf 8657838145) (lf 1062970465587028060) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129505521677) (lf 12886237248) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630345) (lf 16912810108) (lf 1630345) (lf 1630345)) (node (lf 16846250187) (lf 990896931314827284) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 8560280116893024223240) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 8117369123332002562084) (lf 10134560903)) (node (lf 1315106069256880132) (lf 7896026197850478526480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12544308434414017740820) (lf 9298167919530025418806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114405) (lf 13289119814) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 107212047745040) (lf 13288210502) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8855301930079440338968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794719) (lf 1117005965339295822) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 1099000917779185732) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1677910023) (lf 100059182366755) (lf 1677910023) (lf 1677910023)) (node (lf 2072733) (lf 138548935098396) (lf 2072733) (lf 2072733)) (node (lf 7986815079) (lf 860268902083624972) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 7231790284410349322248) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 15033983072) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 864791188308672556) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371817700) (lf 860285396368900132) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277107) (lf 107761535320076) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 8117306064141126238228) (lf 1138821)) (node (lf 1269911) (lf 1080981571400237142) (lf 1269911) (lf 1269911)) (node (lf 1071978770998051014) (lf 14630469676) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 1044940127917113380) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731907717) (lf 3309929) (lf 11140726822) (lf 9731907717)) (node (lf 8486285992611741450374) (lf 8265069165716397735952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711950489) (lf 138551351017536) (lf 16711950489) (lf 16711950489)) (node (lf 66528440393833) (lf 16376127604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035389081661512728588) (lf 878297595049787416) (lf 129757136912476) (lf 10035389081661512728588)) (node (lf 2007189) (lf 8265123213309972791320) (lf 2007189) (lf 2007189)) (node (lf 876647) (lf 122608700391487) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 945866978798223434) (lf 1007727) (lf 1007727))) (node (node (lf 10330320810210796666888) (lf 138546786959395) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 95668786593838) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 990868890211549196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 93467615510536) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1098959680723943444) (lf 1409359877)) (node (lf 4362346521) (lf 8264825971336519286800) (lf 4362346521) (lf 4362346521)) (node (lf 63227757764691) (lf 131953073193006) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3309941) (lf 127554758180906) (lf 10403029131)) (node (lf 58827831894059) (lf 92369177640984) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003407855771) (lf 123159127523406) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410315284712) (lf 1062954527366152242) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10403094675) (lf 107212853379100) (lf 9002902928456405270596) (lf 10403094675)) (node (lf 1107989974220161174) (lf 864776894657429532) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 12818907144) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 990907379560972370) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 927848737836482614) (lf 3959644179) (lf 3959644179)) (node (lf 12027664488512300269574) (lf 105564391243840) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 1004410478975811604) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 8117369107938839773192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 11006312484) (lf 11074183301)) (node (lf 303139) (lf 1134999474738790416) (lf 303139) (lf 303139)) (node (lf 51132995625029) (lf 123157516910646) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 1062954526829281322) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720907) (lf 3359103) (lf 14764703800) (lf 86321394720907)) (node (lf 1433647) (lf 1116976278525018136) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 131956025983066) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084845) (lf 1004411581708681284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182981046451145187346) (lf 11275624532) (lf 1098989367538090058) (lf 10182981046451145187346)) (node (lf 12550824107) (lf 8855274910680699322396) (lf 12550824107) (lf 12550824107)) (node (lf 16443580645) (lf 945830694914506760) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 1062977068226936936) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875817996) (lf 1008911880586788928) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15637979273) (lf 1117005968560816206) (lf 15637979273) (lf 15637979273)) (node (lf 1941613) (lf 1044916484390510612) (lf 1941613) (lf 1941613)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8117450188125295378468) (lf 13355835527)) (node (lf 15369281669) (lf 9297996761853464100880) (lf 15369281669) (lf 15369281669)) (node (lf 12618104422856248672278) (lf 113262180548666) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 14966931530) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301985295) (lf 864780748316999696) (lf 134153707094086) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 117657945423896) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 108864469598278) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838659603) (lf 102259078152236) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 981870486714220572) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 738667311078342668) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 90169080578056) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 16644595832) (lf 270363) (lf 270363)) (node (lf 1053955576127045770) (lf 1135007169977434156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 882810541331480612) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 115458116829196) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 9932570644) (lf 1138823)) (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 16912449580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 1062972118612672548) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11342585993) (lf 3244397) (lf 129753513033766) (lf 11342585993)) (node (lf 128104447402149) (lf 8855401004873196158992) (lf 128104447402149) (lf 128104447402149)) (node (lf 51133398278219) (lf 1116998268757901376) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024313) (lf 1004410480989077554) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 720655664502898824) (lf 927848735823216664) (lf 134156257230956) (lf 720655664502898824)) (node (lf 31339772796967) (lf 9150666008041444212760) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 129755190755423) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 1044946177043005514) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345582600) (lf 13087653934) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1613893) (lf 12215189558) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 1098983321835044876) (lf 15638257833) (lf 15638257833)) (node (lf 3277077) (lf 9127264264) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 9002893894868871446548) (lf 2483134469)) (node (lf 6510092321) (lf 7084252365015470014480) (lf 6510092321) (lf 6510092321)) (node (lf 63227757748243) (lf 1116988373153251374) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 12819185706) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3408249) (lf 11945836594) (lf 13624270987)) (node (lf 837765199679471754) (lf 927833892416241688) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9224371956933029609626) (lf 14362001492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 122608700391480) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 1062957271447371844) (lf 14161207443)) (node (lf 66524816023607) (lf 95667980976156) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 1062964968028889170) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1080971125167358006) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 1135012670488936512) (lf 15503843527) (lf 15503843527)) (node (lf 8255266891) (lf 909832138022010900) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 8707745983091911983112) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 11006509092) (lf 1006706695)) (node (lf 1351843) (lf 9664036880) (lf 1351843) (lf 1351843)) (node (lf 46734814781461) (lf 1008906378532257846) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 12819251250) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79174300680324) (lf 3473791) (lf 108864805060676) (lf 79174300680324)) (node (lf 96218744414351) (lf 7600878297068635340824) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103322218653) (lf 136354475212896) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558109) (lf 945863680263340100) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268876947) (lf 119859855032410) (lf 990907372917112912) (lf 10268876947)) (node (lf 1581243) (lf 9150449837458353291292) (lf 1581243) (lf 1581243)) (node (lf 15906676933) (lf 990866691188293640) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 1099008066416705644) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361557) (lf 688163) (lf 10537361557) (lf 10537361557)) (node (lf 58829979639883) (lf 136350717116500) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 1098983322371915796) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457325) (lf 8707529812508821061644) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3490145) (lf 9002902910864219226148) (lf 1122313)) (node (lf 56628540203047) (lf 9150449830861283524624) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134423) (lf 136351925076026) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 1826896) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 129755928952906) (lf 13892722831)) (node (lf 12282388627) (lf 136349643374616) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 1008926169741606996) (lf 1843297) (lf 1843297)) (node (lf 17249050869) (lf 1004418178912763974) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893319) (lf 1597484) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 12818939916) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 7453223270889304653832) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 1008908577555300396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 1004411579561197604) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 134149814779916) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 8117450174931155845132) (lf 90117)) (node (lf 778263) (lf 1080977173353726030) (lf 778263) (lf 778263)) (node (lf 43435743043599) (lf 1008911876090232876) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 122606553006116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1188959098322862084) (lf 3228003) (lf 9003074047650059616292) (lf 1188959098322862084)) (node (lf 96218610196615) (lf 123154966773776) (lf 96218610196615) (lf 96218610196615)) (node (lf 1843415) (lf 113262583201856) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 14764728412) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1008913528579162128) (lf 15838576720) (lf 13892968591)) (node (lf 1466517) (lf 8855364980474223640600) (lf 1466517) (lf 1466517)) (node (lf 12987084341976450596896) (lf 9150566962934502342742) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549853) (lf 1044943972181205062) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159239) (lf 123151745122339) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 102265856147500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 891817738975625228) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8707601867903835865096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3211591) (lf 115458653700116) (lf 1335435)) (node (lf 8191210140627507527822) (lf 5756068777307456864272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890756686) (lf 1117015860944044076) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507124990184) (lf 1004400584578973734) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 2885787659) (lf 3457393) (lf 11408965674) (lf 2885787659)) (node (lf 1044928033423917192) (lf 6715317487938654404632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104576584825608357357895706) (lf 9150593972437638709312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 105015306485810) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87970662154376) (lf 107213659275292) (lf 1062957271447273528) (lf 87970662154376)) (node (lf 93696104730989123407757334) (lf 927833892684677148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 1004384089891045384) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 1099000918181838922) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 1008913530592428078) (lf 10805780629) (lf 10805780629)) (node (lf 11953940565910645915652) (lf 1116992774421282870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 860280997248581652) (lf 16712081641) (lf 16712081641)) (node (lf 3490073) (lf 115457848393736) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 8117513229723985657876) (lf 9463472261)) (node (lf 10805780625) (lf 8855139796094808195088) (lf 10805780625) (lf 10805780625)) (node (lf 133605361377491) (lf 864791189650931766) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 891817740988891178) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 3187075) (lf 129754318340146) (lf 1155085)) (node (lf 24741897609229) (lf 1134999475275661336) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555816989) (lf 16912449620) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 122609640030264) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 107214598897718) (lf 8707908145663846449220) (lf 1220629)) (node (lf 1531963) (lf 819740899725983772) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 891817738707189768) (lf 7852630117) (lf 7852630117)) (node (lf 8658034753) (lf 1044956072647655516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 1008913531397734458) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 15033761888) (lf 1630405) (lf 1630405)) (node (lf 15906726059) (lf 945860935041040404) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 1098953083654373384) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 134151425392676) (lf 4764917767)) (node (lf 1315075282931302404) (lf 95667175669776) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327135043605) (lf 8265123229802647207990) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 13154902084) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 107213659176976) (lf 127556503011396) (lf 1140973579)) (node (lf 1071961176664260774) (lf 105563317338136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 963883575726997582) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619420) (lf 1044942872669577284) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 702645114753925252) (lf 136350717468792) (lf 9003002015344788996178) (lf 702645114753925252)) (node (lf 16980074653) (lf 123155772080156) (lf 16980074653) (lf 16980074653)) (node (lf 9003074085041038983332) (lf 1062924286098661384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 14631067738) (lf 10805813389) (lf 10805813389)) (node (lf 12175328513094792527882) (lf 1135030262674980960) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 12819136548) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506479) (lf 93467883945996) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 90169885884436) (lf 155655)) (node (lf 1319055) (lf 131954482479188) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 13825065004) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 990896932388569124) (lf 1974385) (lf 1974385))) (node (node (lf 9731907719) (lf 3178857) (lf 107763280150566) (lf 9731907719)) (node (lf 100617059360903) (lf 927820693713305616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761433) (lf 123158187999296) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 15571083368) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 878287699444989976) (lf 129756465823826) (lf 18143082815497)) (node (lf 16443138197) (lf 1116976278525345816) (lf 16443138197) (lf 16443138197)) (node (lf 1153045214564941984) (lf 9298167939321234718810) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056887) (lf 1098987173548294214) (lf 1056887) (lf 1056887))) (node (node (lf 1253401) (lf 131954482479148) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 123156577386540) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 909804096918732812) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375377) (lf 7231871349203642138632) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 134150351650836) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 7084234350616960499728) (lf 4362346525) (lf 4362346525)) (node (lf 1513271053890756624) (lf 105564793733166) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 3178869) (lf 11409162282) (lf 5033385995)) (node (lf 1400875) (lf 702645110390882328) (lf 1400875) (lf 1400875)) (node (lf 138003542139035) (lf 13825114190) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018101) (lf 990896933328093234) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570207763) (lf 10940022812) (lf 1098993765584617528) (lf 5570207763)) (node (lf 135801968320663) (lf 1116985077034582044) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 1004393985495842824) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 127556167467088) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 56630687948871) (lf 1135009371954053178) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063144) (lf 1004400583371014164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490077) (lf 134149546344456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 6567788577942053109796) (lf 10000375941)) (node (lf 15100813457) (lf 92368641097744) (lf 15100813457) (lf 15100813457)) (node (lf 1089988771729391762) (lf 113261912113206) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 990896932791222314) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 13556596792) (lf 9887580933094851559428)) (node (lf 1351104630041640972) (lf 10200907800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 68725987057749) (lf 136353804124246) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 134153237332024) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 1376419) (lf 8117513257211776352326) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 837755298235498524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564517) (lf 909801897895477256) (lf 7852564517) (lf 7852564517)) (node (lf 17249050873) (lf 1062972122370768988) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 13087801408) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637995657) (lf 113260972638286) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 990873288258060308) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 8707908112678497615880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 8560090981101837107236) (lf 11208302727)) (node (lf 10773348923200854310916) (lf 9150404794865009737744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761367) (lf 9150666024534118629430) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 13288333382) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 878297594512916496) (lf 120959567364166) (lf 5301723147)) (node (lf 1466419) (lf 9298023787849274884120) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 8043744299713359953998) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 909835989198389318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 100060054863916) (lf 3691192343) (lf 3691192343)) (node (lf 138551351525532) (lf 7896134290838605381660) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047274567) (lf 666609717040283660) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 7748299118475156291592) (lf 3285391) (lf 3285391))) (node (node (lf 14832345237) (lf 16107462768) (lf 14832345237) (lf 14832345237)) (node (lf 129206509461643) (lf 12214255660) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554573168868) (lf 1004400584444756004) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309875) (lf 108861046964236) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 91269397528596) (lf 1204357)) (node (lf 1269903) (lf 1008926174237950042) (lf 1269903) (lf 1269903)) (node (lf 999912930287337614) (lf 15033172012) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695761) (lf 1044925280483532836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342520453) (lf 3342697) (lf 115459861659686) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 1008885487811330064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2039961) (lf 927847081992372288) (lf 2039961) (lf 2039961)) (node (lf 66528440295481) (lf 16375513183) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10035389081661512728584) (lf 864780748853870616) (lf 134155183489116) (lf 10035389081661512728584)) (node (lf 16443023509) (lf 8855446045267516456984) (lf 16443023509) (lf 16443023509)) (node (lf 942183) (lf 122608834625599) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 1004418179181199434) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598996) (lf 138546787147820) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 1080959579355742254) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 1044940126306500620) (lf 16175145191) (lf 16175145191)) (node (lf 3522833) (lf 7453250292487068925960) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 6509830169) (lf 8855121781696298680336) (lf 6509830169) (lf 6509830169)) (node (lf 47834460741651) (lf 136351119769646) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332435) (lf 1044957720237375526) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476770955) (lf 3342709) (lf 129753781469226) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 819747501359153176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 131955220676686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1062972119552196658) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 8117477227315245695044) (lf 12013707411)) (node (lf 1107989974220062870) (lf 10469343260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990851) (lf 9127583752) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 990907373118521426) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 1008911880922333248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 891817739512496148) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 882780298319167496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 107763145932836) (lf 13221666949)) (node (lf 319523) (lf 819734300642869264) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 131953610063926) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329300565) (lf 1062972119015325738) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86321394720901) (lf 3383707) (lf 15570108472) (lf 86321394720901)) (node (lf 61026049777679) (lf 1134990677302935576) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103322218715) (lf 136354072559706) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084829) (lf 909834883244310596) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182981044251920580612) (lf 13087604820) (lf 8117513259410799607882) (lf 10182981044251920580612)) (node (lf 12550758555) (lf 9150422815860589019164) (lf 12550758555) (lf 12550758555)) (node (lf 15638241477) (lf 1004418174752014344) (lf 15638241477) (lf 15638241477)) (node (lf 17249018097) (lf 1062977062656868447) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164980977407000588) (lf 1116998271643877440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1908873) (lf 1135020367070330958) (lf 1908873) (lf 1908873)) (node (lf 68727060930605) (lf 1062954525352886292) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 81373255860236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8560172045895129923620) (lf 11208417415)) (node (lf 1026913085091496068) (lf 105562780467216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12618104422856248573974) (lf 12482936890) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 655423) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 10939924496) (lf 13556645962) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 119856968712216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 9150593980134220103758) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 122608834707526) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838659591) (lf 107214866432044) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 8043744272225569259548) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1004392886252634124) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 6567779555349635563528) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 16913031292) (lf 270359) (lf 270359)) (node (lf 1053962173196812426) (lf 864793387331960876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1004410480049553444) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 120955675049996) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 107762072190996) (lf 1204359)) (node (lf 1564823) (lf 1080987066810892384) (lf 1564823) (lf 1564823)) (node (lf 62128917192783) (lf 123151745450028) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 1098983323445657636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342651529) (lf 3211631) (lf 134151559610406) (lf 11342651529)) (node (lf 128104447402121) (lf 8855419019271705673744) (lf 128104447402121) (lf 128104447402121)) (node (lf 67626206978131) (lf 1135012667535818816) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259515496) (lf 891817741525762098) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 1008913529116033048) (lf 990889780730855474) (lf 720655664502898824)) (node (lf 31339772796951) (lf 92369446076444) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892581) (lf 860264503768612872) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1044946171204460618) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 927848737299611694) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459221260487139394) (lf 927841590071377974) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145189) (lf 860277698713649172) (lf 16175145189) (lf 16175145189)) (node (lf 3293461) (lf 107761266884616) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 7748524305053594992660) (lf 4630618117)) (node (lf 10805813401) (lf 85771570872336) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020456222141603906) (lf 102266795671606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 14966669354) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3424633) (lf 107764085456946) (lf 11476885643)) (node (lf 1053944579064422562) (lf 92369177968664) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956382669815962) (lf 14630469716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 122608834625592) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013756563) (lf 11275624492) (lf 1098986069003206724) (lf 12013756563)) (node (lf 66524279136281) (lf 783712102706954268) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 105012487716872) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 1062972121699680338) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 12483584058) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 13825802318) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 909808494965243924) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 9002893888271801679880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 115459727441956) (lf 1543577607)) (node (lf 1368227) (lf 79170474704912) (lf 1368227) (lf 1368227)) (node (lf 64327135158293) (lf 1116992771199762486) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 14966734898) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771571798154) (lf 3506559) (lf 111063828348996) (lf 85771571798154)) (node (lf 131403384971431) (lf 8264961083723387158552) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553499295962) (lf 138553498501216) (lf 138553499295962) (lf 138553499295962)) (node (lf 70926889492573) (lf 1004418178778546244) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537312403) (lf 123158389915744) (lf 1098993765584617552) (lf 10537312403)) (node (lf 12953542813) (lf 113260167282716) (lf 12953542813) (lf 12953542813)) (node (lf 15906676901) (lf 1004423672310235144) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 5460866824533992112136) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361549) (lf 1335380) (lf 10537361549) (lf 10537361549)) (node (lf 58829174300683) (lf 138549740404820) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788191944845590572) (lf 1099000914557960212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522861) (lf 90169349013516) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 990882084149657636) (lf 13745036271623)) (node (lf 56628540137479) (lf 113259361976336) (lf 56628540137479) (lf 56628540137479)) (node (lf 14430036119) (lf 138550948364346) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 14094426194) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 107212048072720) (lf 134153975529546) (lf 11745222795)) (node (lf 16308953267) (lf 138548666662936) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695248) (lf 1080987063388209236) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050861) (lf 990900782491205702) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282175639) (lf 113262784528428) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 8855446047466539712540) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 860285394758287372) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 738665111048454152) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 61028331806795) (lf 1116994970222805036) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194319) (lf 909832139095752740) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 882782497342423052) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1098955282677628940) (lf 155653)) (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197556239) (lf 1080969471201902636) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911023) (lf 945860936114782244) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188963496369373188) (lf 3260771) (lf 93469628776486) (lf 1188963496369373188)) (node (lf 127005338443943) (lf 131951059927056) (lf 127005338443943) (lf 127005338443943)) (node (lf 16711950551) (lf 12885590080) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 14967079004) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 16375513168) (lf 7600842263877932630150)) (node (lf 2007219) (lf 9150512885654113337368) (lf 2007219) (lf 2007219)) (node (lf 17248821469) (lf 9298140915524447191126) (lf 17248821469) (lf 17248821469)) (node (lf 16980484317) (lf 1062958376529264710) (lf 16980484317) (lf 16980484317))) (node (node (lf 14429642887) (lf 123156241842220) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253865320480) (lf 105564391079980) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642343) (lf 891789698409218060) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 9002749773083725561864) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3227975) (lf 120956211920916) (lf 1597579)) (node (lf 1318945) (lf 756688309945827344) (lf 1318945) (lf 1318945)) (node (lf 1513262256791076880) (lf 1135030259721961516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753663541484) (lf 122606687027238) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033271307) (lf 3482023) (lf 107763548586026) (lf 5033271307)) (node (lf 1044928033423917192) (lf 6862891440528599253016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510733439179) (lf 9298167925027583557696) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 122607492530226) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1204243) (lf 107212853051420) (lf 1098986069003108408) (lf 1204243)) (node (lf 100617327796375) (lf 92369446404124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 860277697908342792) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 115461539381328) (lf 2056431) (lf 2056431))) (node (node (lf 10268876937) (lf 1080971124630487086) (lf 10268876937) (lf 10268876937)) (node (lf 15369543813) (lf 1135007172930797622) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803241) (lf 12819005460) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522841) (lf 120955406614536) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 12953329817) (lf 819747500822282256) (lf 12953329817) (lf 12953329817)) (node (lf 120410953375891) (lf 8265006136212335362102) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 909832139498405930) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 3219847) (lf 134152364916786) (lf 15944059559947)) (node (lf 59926403964965) (lf 819738698689380376) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605909) (lf 119861129461846) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 120959097602104) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944596496403) (lf 107214867333178) (lf 9003056050843736145988) (lf 15944596496403)) (node (lf 32439015923739) (lf 8855256896282189807644) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 891787499385962504) (lf 7315693637) (lf 7315693637)) (node (lf 8657969249) (lf 1044956066809110620) (lf 8657969249) (lf 8657969249))) (node (node (lf 15944730714125) (lf 1080971125435793466) (lf 15944730714125) (lf 15944730714125)) (node (lf 15637995717) (lf 16107503728) (lf 15637995717) (lf 15637995717)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 8117513223126915891208) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 7305712384087305895972) (lf 4765048839)) (node (lf 1315106069726666786) (lf 7084369458605781860368) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12544200348022960848916) (lf 8855446061760190873654) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028069) (lf 13154115652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 89619861700624) (lf 129755526299716) (lf 1140973575)) (node (lf 1071961176664260750) (lf 7600923333064909127704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553499295900) (lf 981897974504915022) (lf 138553499295900) (lf 138553499295900)) (node (lf 14020102025499227553884) (lf 1062972120760156228) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 136352529449080) (lf 9003074085033454960744) (lf 1237015)) (node (lf 1581213) (lf 131951865233436) (lf 1581213) (lf 1581213)) (node (lf 1892455) (lf 1098983321566609416) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 6051198663690790535176) (lf 3195139) (lf 3195139))) (node (node (lf 14832378013) (lf 14631329882) (lf 14832378013) (lf 14832378013)) (node (lf 12175328519691862294538) (lf 11677319212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957302051044) (lf 11006631972) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522863) (lf 97865930522636) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 688172) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 990882084351082532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92919001325703) (lf 3211625) (lf 108862791794726) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 7896134284241535614992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2040033) (lf 131954281152576) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 15839256684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361882121) (lf 92369916723224) (lf 134154512400466) (lf 44531361882121)) (node (lf 1351829) (lf 1134990677303263256) (lf 1351829) (lf 1351829)) (node (lf 843877) (lf 9150666047623862812768) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 1099000917913403462) (lf 1056863) (lf 1056863))) (node (node (lf 13745439023113) (lf 136347495268387) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 136350717116460) (lf 614467) (lf 614467)) (node (lf 1621361843598311524) (lf 945832893937762316) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408145) (lf 7305658325498614562824) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3162443) (lf 882786895388934164) (lf 1089541)) (node (lf 6509830173) (lf 83572547584016) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 11677630510) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 122606687223846) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 3195253) (lf 115460130095146) (lf 5033517067)) (node (lf 32438747504683) (lf 8264843990133075312664) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003407855819) (lf 117661569302606) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 1004423675128807474) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570453523) (lf 13087506460) (lf 1098999263142838328) (lf 5570453523)) (node (lf 855784546461073558) (lf 1134999475544096796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 860280996443275272) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 134148203872319) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 12215148598) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 12886278208) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 122605479067668) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 801715504221143048) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 93469494558756) (lf 11074117765)) (node (lf 15101075617) (lf 963862688898400272) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970752647314) (lf 12214501430) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 1004423674591936554) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 655416) (lf 9887652990688889487364)) (node (lf 1351139264859291684) (lf 1008889885857513496) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 53332555767837) (lf 138552827412566) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 134155384815672) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 1597608) (lf 9002956972751445442630) (lf 10182728842672787832836)) (node (lf 11585104751532957909018) (lf 7896044218846057807900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 1004413776705437704) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 1098999268176199772) (lf 17249050865) (lf 17249050865))) (node (node (lf 10477894764999764770828) (lf 963875884313002048) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1908933) (lf 963883581229940814) (lf 1908933) (lf 1908933)) (node (lf 15772246187) (lf 1004423673115541524) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 9003056017858387312648) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 990882084149461028) (lf 13355786375)) (node (lf 11342749829) (lf 102264245534736) (lf 11342749829) (lf 11342749829)) (node (lf 12618104422856248672326) (lf 9298239977124063477814) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982863588) (lf 14966898758) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239495) (lf 878301992559493136) (lf 127556637229126) (lf 3154239495)) (node (lf 63225878470707) (lf 113259898847256) (lf 63225878470707) (lf 63225878470707)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 909835982755938374) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 107214597963820) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1004384090159480844) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 9002677715489687502856) (lf 3293443) (lf 3293443))) (node (node (lf 14832345229) (lf 16107724912) (lf 14832345229) (lf 14832345229)) (node (lf 1053962173398212802) (lf 1008906378532012076) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 105014366765092) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 111060070252556) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 93468420816916) (lf 1335429)) (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 1071978770998050958) (lf 16107044908) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 1062954526426628132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 92919001391241) (lf 3178861) (lf 120957419880486) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 1080943082922999824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 136354475983000) (lf 8265069192104676802624) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926621122665) (lf 16376389748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79724190736521) (lf 10939990040) (lf 129757942218856) (lf 79724190736521)) (node (lf 134152365310100) (lf 9150593950447406153752) (lf 134152365310100) (lf 134152365310100)) (node (lf 942187) (lf 122609640030271) (lf 942187) (lf 942187)) (node (lf 974943) (lf 990902975072010314) (lf 974943) (lf 974943))) (node (node (lf 10330428896601853558792) (lf 878301994572759086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 1135002774884286510) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1044912086343999500) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 8117333079141820743688) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8117450179329202356244) (lf 4630585349)) (node (lf 4362346513) (lf 9150269686876188377104) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 981880382318870574) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 1062972118746890278) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 3252619) (lf 134151828045866) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 864783497632940056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191345281055680184474) (lf 136353267253326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 1098983324385181746) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 9002920942854914785348) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008892084880769052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 14966390792) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 1004423677276291154) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 1080969474960392256) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 891794096455729172) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 1044909887320424456) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 108862657576996) (lf 13221798021)) (node (lf 352291) (lf 837748699420786704) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 136351656640566) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 1098983323848310826) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702640716170477700) (lf 3408255) (lf 15838576696) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 95667712540696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709890977949) (lf 138553095848026) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 1004413780731969604) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182981046450943836164) (lf 117659019796566) (lf 9002956974950468698186) (lf 10182981046450943836164)) (node (lf 16845856939) (lf 105563585773596) (lf 16845856939) (lf 16845856939)) (node (lf 15638241445) (lf 990866690986729480) (lf 15638241445) (lf 15638241445)) (node (lf 17249018081) (lf 1099005865245966440) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875768844) (lf 13825761358) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127556637982856) (lf 123156577386580) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 1062930883168428052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375405) (lf 666609714423037964) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 8707745998485074772004) (lf 13356032135)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 14430134471) (lf 119859250413626) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 1564752) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 13087408144) (lf 120959835799626) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 9298167932724164952142) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 945864786217418822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 1335340) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 8855401011470265925660) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1004393985764278284) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 7231862342004387381256) (lf 3449251) (lf 3449251))) (node (node (lf 270351) (lf 113255335444515) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 927843783054671916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 891817740586237988) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211577) (lf 127552744914956) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 108861583835156) (lf 1335431)) (node (lf 1826967) (lf 1080987068958376032) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 131948912214060) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347177) (lf 1099000915631702052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 91264834273318) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 8855446040869469945872) (lf 128104447385737) (lf 128104447385737)) (node (lf 67626206978123) (lf 8043744292016778559552) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943288) (lf 1004411580500721714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 79724123619464) (lf 1080953530968047640) (lf 107757508788280) (lf 79724123619464)) (node (lf 30239992635415) (lf 783718704608559132) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 630578720997998600) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 1062960575552520266) (lf 2105583) (lf 2105583))) (node (node (lf 10268893333) (lf 107214061338670) (lf 10268893333) (lf 10268893333)) (node (lf 1459212463387459588) (lf 100066833104950) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016101) (lf 738671709124853780) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 108860778528776) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 7748542319452104507412) (lf 2483200005)) (node (lf 10805813393) (lf 7600761199080276983824) (lf 10805813393) (lf 10805813393)) (node (lf 102158438002440724053245970) (lf 8855274924974350483510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 860285396771553322) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3449251) (lf 108863597101106) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1008898685709058072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810525) (lf 15033172052) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 122609103093816) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 13087604780) (lf 8117513256112264724548) (lf 14161240211)) (node (lf 66524816023577) (lf 8855220867485170778140) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 122604673761288) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 1098993765584617535) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 13087752250) (lf 14698111123) (lf 14698111123)) (node (lf 14430036103) (lf 1376340) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1004413777510744084) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 8117459179931387346952) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 120957285662756) (lf 2617319431)) (node (lf 1400995) (lf 1008885487811002384) (lf 1400995) (lf 1400995)) (node (lf 64327672045637) (lf 1135007169977679926) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250566740) (lf 516152) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85771370446980) (lf 3539327) (lf 13153992772) (lf 85771370446980)) (node (lf 131403384971407) (lf 8855256894083166552088) (lf 131403384971407) (lf 131403384971407)) (node (lf 123160135155868) (lf 136355548954736) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727329366109) (lf 990899676537126980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537345173) (lf 131952670957680) (lf 1044956066809086032) (lf 10537345173)) (node (lf 16980123835) (lf 10469670940) (lf 16980123835) (lf 16980123835)) (node (lf 16443547845) (lf 1044940126038065160) (lf 16443547845) (lf 16443547845)) (node (lf 17248821441) (lf 6051162634893771505672) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345243) (lf 1597524) (lf 14832345243) (lf 14832345243)) (node (lf 58829979607051) (lf 1008926174573494362) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091627) (lf 1004393987374891044) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 738667308461096972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 8117513238520078680100) (lf 13745036271621)) (node (lf 10847144907794593103878) (lf 9664364560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16577650839) (lf 9150566947541339553850) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 14093639762) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 963877532305375248) (lf 14093533264) (lf 13892706443)) (node (lf 133603213598867) (lf 927825091759816728) (lf 133603213598867) (lf 133603213598867)) (node (lf 12986944728738600452128) (lf 1117015860944044116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050845) (lf 990900776048754758) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429659287) (lf 13086916652) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 9150593952646429409308) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 105012756152332) (lf 16577781959) (lf 16577781959)) (node (lf 3260681) (lf 7748371176069194350600) (lf 3260681) (lf 3260681))) (node (node (lf 516123) (lf 1008919577168183374) (lf 516123) (lf 516123)) (node (lf 61028331806791) (lf 1135009369000722476) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 909817291058266148) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 76971183112204) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 8117513225325939146764) (lf 286725)) (node (lf 1319067) (lf 123156241842260) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 1116998268757737516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 945846088077295652) (lf 16040714415) (lf 16040714415))) (node (node (lf 1188963496839159814) (lf 3309923) (lf 97867675353126) (lf 1188963496839159814)) (node (lf 100616656707719) (lf 136349106503696) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101255833) (lf 117660629778496) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 15570821224) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 120960372670546) (lf 1187857)) (node (lf 12013838485) (lf 1008889885857841176) (lf 12013838485) (lf 12013838485)) (node (lf 15101304993) (lf 8855446081551400173658) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 1062958370959122502) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 123151745310764) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922720) (lf 1376300) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642341) (lf 1004411577950584844) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 91268592222216) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3260743) (lf 127553281785876) (lf 1335443)) (node (lf 2214830105) (lf 6420151563962208682000) (lf 2214830105) (lf 2214830105)) (node (lf 1513271052884099088) (lf 1135043453861691436) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541480) (lf 1004410480183771174) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885804043) (lf 3506545) (lf 108863060230186) (lf 2885804043)) (node (lf 127554691580040) (lf 7084252369413516525592) (lf 127554691580040) (lf 127554691580040)) (node (lf 138003542139091) (lf 9150666030031676768320) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 945860937054306354) (lf 16712130805) (lf 16712130805))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 120952453726264) (lf 1543675923)) (node (lf 135801968418983) (lf 1008898685977493532) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 738665112055087112) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 122609640030288) (lf 2056415) (lf 2056415))) (node (node (lf 10805780617) (lf 1135014320159031342) (lf 10805780617) (lf 10805780617)) (node (lf 125357547602052) (lf 12483625018) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145129) (lf 14966489108) (lf 16175145129) (lf 16175145129)) (node (lf 3375389) (lf 127552476479496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 9003001981259928535060) (lf 11074084997)) (node (lf 15100813465) (lf 864783497096069136) (lf 15100813465) (lf 15100813465)) (node (lf 1089990970954113218) (lf 8855301946572114755638) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 105014769614890) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 3375485) (lf 13153894456) (lf 15944059559941)) (node (lf 59926403964941) (lf 837753097467297816) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398294557) (lf 123159664394326) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 122610311200824) (lf 16846315707) (lf 16846315707))) (node (node (lf 46730922074131) (lf 105564391891008) (lf 9003074065242245660740) (lf 46730922074131)) (node (lf 67623924949035) (lf 9150404801462079504412) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 1004411577682149384) (lf 7315693605) (lf 7315693605)) (node (lf 8657969217) (lf 1062970471157170268) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 1135014320964337722) (lf 18143888187405) (lf 18143888187405)) (node (lf 1908935) (lf 16644374648) (lf 1908935) (lf 1908935)) (node (lf 16040943787) (lf 1004418175557320724) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 9002956938666584981512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7748434241857140441124) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 100065222246416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12544308438262509879316) (lf 9150593966940080570422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980582645) (lf 14966882372) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 79169333854224) (lf 134153572876356) (lf 3154255887)) (node (lf 1071961176664227982) (lf 8265006119719660945432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 1008919572671791182) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 1098986074036666436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1677910035) (lf 138551552704636) (lf 1677910035) (lf 1677910035)) (node (lf 2072769) (lf 136349911810076) (lf 2072769) (lf 2072769)) (node (lf 7449944167) (lf 1099000913752653832) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 81372987424776) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 15033720928) (lf 10537312397) (lf 10537312397)) (node (lf 129207314800843) (lf 837769590141796396) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168874) (lf 14966620196) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162419) (lf 9395699724) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7748371182666264117268) (lf 1106053)) (node (lf 1826977) (lf 1008923977362178134) (lf 1826977) (lf 1826977)) (node (lf 131405532684431) (lf 14362001452) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 1004423674189283364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11342520455) (lf 3228009) (lf 111061815083046) (lf 11342520455)) (node (lf 8486322024707362447522) (lf 8043708236831480463376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1843353) (lf 136352327729216) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 15838576735) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 107213659242520) (lf 127558113624156) (lf 10035172900632860393480)) (node (lf 2007205) (lf 8043744270026546003992) (lf 2007205) (lf 2007205)) (node (lf 827427) (lf 122605479125012) (lf 827427) (lf 827427)) (node (lf 1007735) (lf 122609103142986) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 136347495456812) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 138549740404780) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 1004418175020449804) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3457297) (lf 7453232278088559411208) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3195211) (lf 990873288056438804) (lf 872488965)) (node (lf 2214797329) (lf 7600743184681767469072) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 123156980039726) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 1004418176765280294) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3277173) (lf 120957688315946) (lf 9597722763)) (node (lf 32438747488267) (lf 9150287705672744402968) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410684874907) (lf 119860592590926) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018089) (lf 1044940128856637490) (lf 17249018089) (lf 17249018089))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 8707755023276515573828) (lf 10134659219)) (node (lf 1107989974220161190) (lf 819740897712635932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 9127321608) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 134155384815696) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 13087719478) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 927847087629516864) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 882786897200971796) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 7748434226463977652232) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 97867541135396) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 1116985076229275664) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8929206034056095482002) (lf 117659958689846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 1044940128319766570) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 14093533240) (lf 9887652997285959254020)) (node (lf 1351139264859242508) (lf 1080947480969183256) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 68725987057693) (lf 123159932829786) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 891820484734795844) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 113262785265742) (lf 9003002008747719229510) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 8043618171436002656284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906709733) (lf 945860934235734024) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 1099000919389798492) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164982626875818004) (lf 963877535526600768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613961) (lf 1080977171541786702) (lf 1613961) (lf 1613961)) (node (lf 9224444023324234301610) (lf 1044940126843371540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 9003074032256896827400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7748515306650433257508) (lf 11208351879)) (node (lf 15369314469) (lf 8264979093723850162192) (lf 15369314469) (lf 15369314469)) (node (lf 12617996332616565440534) (lf 105565599039546) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 13557555274) (lf 2023543) (lf 2023543))) (node (node (lf 5301723143) (lf 878304191582781456) (lf 129755660517446) (lf 5301723143)) (node (lf 63225878437907) (lf 10201235480) (lf 63225878437907) (lf 63225878437907)) (node (lf 778319) (lf 9298122896727891165262) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 1004413780866187334) (lf 16980599029) (lf 16980599029))) (node (node (lf 3691175955) (lf 102258474057763) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 8855364982673246896156) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 860277698176778252) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 16644333688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 981897982089117834) (lf 1116992771199516716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 122606552809508) (lf 7584211023) (lf 7584211023)) (node (lf 3359031) (lf 9395896332) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 97866467393556) (lf 1597573)) (node (lf 1826971) (lf 1080983770423492698) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 16643981356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 1062939679261450276) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268844169) (lf 3195245) (lf 127554489745446) (lf 10268844169)) (node (lf 92919941079177) (lf 1116971880478834704) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794139) (lf 9150512907644345892928) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 882803389875388466) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 13087473688) (lf 134155988795496) (lf 88520417976457)) (node (lf 1499191) (lf 9298167903037351002136) (lf 1499191) (lf 1499191)) (node (lf 876579) (lf 120959097626716) (lf 876579) (lf 876579)) (node (lf 115457138689183988937637950) (lf 1004423676739420234) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598984) (lf 11678277678) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 864791195288076342) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1062926485121916940) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195157) (lf 97865662087176) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8707745989688981749780) (lf 1409392645)) (node (lf 6509830161) (lf 9297843639466133225488) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 1008901980485746734) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3375481) (lf 801734197529428010) (lf 11476787339)) (node (lf 129204361715851) (lf 11275534360) (lf 129204361715851) (lf 129204361715851)) (node (lf 9224371956933029675162) (lf 138552290541646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 1099000916571226162) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 990899676335702084) (lf 12013723795)) (node (lf 35737953558553) (lf 1080949679992438812) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 860285394489851912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 1044950569250971730) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 10537361547) (lf 10537361547)) (node (lf 14430101703) (lf 1116998271979421760) (lf 14430101703) (lf 14430101703)) (node (lf 7449960523) (lf 1004411578487455764) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 7748515291257270468616) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3424597) (lf 111061680865316) (lf 1105927)) (node (lf 417827) (lf 864770297587662864) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 9150512902146787754038) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 1099000916034355242) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 3441023) (lf 16375513144) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 100065759117336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103053766813) (lf 131956428636256) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 122608700489796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182981046451145187332) (lf 117660831776854) (lf 9003002010946742485066) (lf 10182981046451145187332)) (node (lf 9224227823600260169882) (lf 8265006121918684200988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 990896930509520904) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 1099008064269221996) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 13826023502) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 131952670539860) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1062972117538930708) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391789) (lf 7231790286609372577804) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 9002893903664964468772) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 8855301925681393827856) (lf 30239724199943) (lf 30239724199943)) (node (lf 16577650899) (lf 131953878499386) (lf 16577650899) (lf 16577650899)) (node (lf 7986896983) (lf 778320) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 127556905664586) (lf 11745239183)) (node (lf 12550856883) (lf 131951596797976) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 981902372551442516) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 945864779774967878) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893331) (lf 548908) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 8265123215508996046876) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 860280996711710732) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 778273) (lf 113262784577614) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 963872580610506796) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 891802892548751396) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 129751768203276) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 111060607123476) (lf 1597575)) (node (lf 1564815) (lf 1135030264486920288) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 1008923970718318636) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 12819152934) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1138699) (lf 3375473) (lf 9002902911963730853926) (lf 1138699)) (node (lf 92919873962120) (lf 756690509505986584) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133398212635) (lf 8265123235300205346880) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259515448) (lf 909832140035276850) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662170764) (lf 1080971123154092056) (lf 945863679390810168) (lf 87970662170764)) (node (lf 65424633258023) (lf 819747501627588636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 1004379691844468744) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 1062960569982378058) (lf 2105567) (lf 2105567))) (node (node (lf 10268893321) (lf 963877534318641198) (lf 10268893321) (lf 10268893321)) (node (lf 1459221259480481796) (lf 1008906383364194358) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899561) (lf 1004392886789505044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375385) (lf 111059801817096) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 945837291111841812) (lf 4630683653)) (node (lf 12953329821) (lf 8043483056850111528976) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020455122562727954) (lf 105565330604086) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 122606955462698) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 3506553) (lf 11946033202) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1080956279747117080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332555817045) (lf 16107044948) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 14965932088) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 107214062026798) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 1405158271937331224) (lf 7084369465202851627036) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 7047258181) (lf 882780300131205128) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 1098993770618060882) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 107214866645050) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 14362673238) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 105013293219860) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 9002902895471056437256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 127554355527716) (lf 4764803079)) (node (lf 1466531) (lf 1116971880478507024) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 8043744286519220420662) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 1564728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771571798148) (lf 878285499884830736) (lf 115461874925636) (lf 85771571798148)) (node (lf 131403384938639) (lf 102264782405656) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135030266232520860) (lf 138554572243056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 1004423676336767044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876933) (lf 131952670539843) (lf 1098999263142838352) (lf 10268876933)) (node (lf 1532061) (lf 117658213859356) (lf 1532061) (lf 1532061)) (node (lf 16443547813) (lf 1044909887320743944) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 76974940848136) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88521223348365) (lf 14362632278) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 1080987067146436704) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091621) (lf 1004396186398179364) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 8117306059743079727116) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 8707908128071660404772) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 117657408552976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804116164807) (lf 9150593969139103825978) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 14966997074) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 981891930814890000) (lf 14764703824) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 7896134288639582126104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 8265123247394833252438) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 1004423676470984774) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 117660831105068) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047669792) (lf 9150666010240467468316) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781927) (lf 122604942196748) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 8117306057544056471560) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 1008919579315667022) (lf 778267) (lf 778267)) (node (lf 44535523106831) (lf 12885426220) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943823) (lf 1004413778584485924) (lf 16040943823) (lf 16040943823)) (node (lf 3473723) (lf 1044912086343680012) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p32790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4179921102a94ade090806f05214ad60c992b390ea1e8645e87a085cb0a34149857b05c91ec63d88204a563132c92f52af807e0e82956c155255748941d0486190f621823f8c8bd0fe14aa62fe8620a54f090c09052a58cb24a8e1d092a1903a22c294fc12917454a763cd88b0a53715fc2bb86b0a53315641d352978bba177c29b5295837e465a16fc73505be088a949c0750b020f02948c0ff01f600aa1d0c38907414a3e294801f05214a36274874909fd4a2e938861e88970e5c2255289899a497a943c37b01ee466a942c2590aee480c0078292a50708ac940c1ad039d49fe22d913ca4f71d042769275085e219443388d3119621c442d927b09fd49f60d684ed24ea10bc432886711a6232c3d3885b039e49ee0f98470a4f31d042668b9724ef08b443e81cf0f5b204c3d6525f8472497a93ac1b30d7a10bc2505273812e41be12181a8a01f403c837900d08aa41c2281c4e90a0549c62fc85f70a6d49be1bc817b065949b643a88bb917a22ea5cbc4e9045a133427f494992922ad419c8ab292930cf419d8b96921f243c19e8948a4d708ac92f8bd4a4d315dc2d5526780d6011404e52238ac2488a8a0d047228211648b14ba3871200fc0a992250741112e324844a95832e8c56052659bb63d0422c8ee8a4c7439c81584592219112e09f844aa4c32d9c2668cd8a4bf13a43a484ff23c60e1292ec3950b9a14da92dc207042206a25dbc04700d602725d1cbb7066e2e8a92cc20f043a06a292bc055074d495609a844ca4a7005c00f809ca4a3491c925524f80360272926c4f509e21252925c06b0525492627984f5088d491e2bf857b0e690bce12b82f2a48b08ec0d45011872e04d4225500fa48a403c2289010a48b117c22c907ca3bf1d348ef5243872e112a920c56b00be1634042923f91221dfe437877ea27743c487d83f9220944c6898913507f244ea91ec25b0aee0a3a3b9c0e705ad15be2b78631063e146413f8773111148ee2e680bf057d0b9e1bd82e6a47314fc2c6523785c6181630286010a6d0e761c4839ca46b095405182b4870f1d741c352338a7e0e82918c25906620a52917cf99021a3f9a916c7390dc548ae01d83a38a8a0e8a40ec86f103948a68d181528f3721bc3cd52278712072c8d791db244b207c3cec8050f39488e02a80dea2ef16048bb52218be20dcc07382d4a43f03dc08f521d8be2174c30b521b8e7a0e0a90cc4e90e8a10842805217871215141cf5215821a2a0a909c7cf0f7548463f38794a41f47cc3a58734a41b0e4c27b84f50781482e1258272a2c302b415947e791861f9a091cc130ba6336a08ec1230416047289cc0f9023520ee41d854b0a8e451a41dd0750a8641da3bbc777227215248b047778a86151489d477589d2216442e87770eea21c441d850103ea1022904c13f089d0c861b88320a40f00d41cf8081240b1dec40b52038aaa037a8b3c36d22cd480601a839e80e30e4c0388103078142de12a8257216d47fe2aa91fd809a037a8fdc421083629ea8fcc8070fbb234c3ee51f7841a087c08d51f590e61ea646587a8a3e71b0435f8536a3e30924139c0f70241037e12c827281b7036c00880de8523096c14851ef816a0fc28bbc25b22ed47b61ba8757070d47ae1ba8386a3d307ec088441589ee040c20a51e7816a0fca8f2c54f0b8217928f1c80f10f321ec43c51e1809604bc01551df8bee1cd28eec24d070d225628c88950bb5476e231812902a947662a08268a3af15c403283b4a3ab099c8e9c08323a31ef43bdc8c50ef5473e2fe8624a39b070c24b91cb8d9e138a8e4c74d0e0d471e44c87bea38b1b742ed51c3805e043406651c18ec620528dfc7050bcd46f628c8895912a230c43f51bb8dba118432d426b84a200e4164826aa37316d416385d8a36f0d4c11151b5873e176c8d9c819113322d444c51b183c6045c06a476b8ed622bc32d482d8d16061c19841a1905a230c40a419b8342066c11151af8a9200fc23183a2a35b14cc28f83a6a357187430d8734a353116c0958154a34f152c13551a5845a081427f87af11a621c28d1c7c10f3322743cc51a18f4621ec45f519f8bf618928cec20b04120b9c3958332a33717f4173519986e205ac33a83230d461fbc46988b6a32f1b0c25b518f8d521abc39a4629872a463a311c6230e3a18a28cac5b30bb5463e2e680bf07e140c61879030800f001c002918e825f04c40978222a3271f9c46188aa882b181c20a519186f60b928c7c62f05e51f3627b84148ee71dcc3e6518d8f9620a643788289043230c41647638ec620828c5c8211186222a41ac39110691f3e46187cea313208c417518782fa088a428c76b10a146162b583b2911b16343b3c76711191fa63b587e890471d9c41148358aba0e9a170c37b05c11dbe3b788348f8f230c3e351838ada16323c7c8770bd722943c741818302061401545e78bd614742f35181830605fc015517f82f205dc015517d8d8606e425b517b81ce044a8bcc6250a9e189a8bbc075052545d63fc88d3118d0e161b68384a2e7032408750b39fc60b2485951719fb64184163904ca2df0b247fc516d84b6007c294829484cf0944133516b93ca10bc4f05169a186184c8604fd180de01cc1114f5d809e0e9a7adcf5d1eb600bc0198fd09eb73d747b280391eb53d760188037007a3d728b3c2390705) (ReplayFast.packedGroup 6 0x189a9a5c09923e14d260a58192a60308b421080c924324c0443b81fb0bd604429a3c67902ea11ca9a2c095048604629a1c17b06614d0602580d6a67f0e14984811083771b1c0dd42fd81ea04820ddc1bb05fa0d5a99ec0992415233e98892f50c2d1ec63d487b08f5b1eb4467533b8132047299cc5a70c454cde07c8120a66b06cc35e834ea66705ec1995331812e4a9a997c06b05214cb615e8356a6570b14842532981f2105c31383cb02414c9e96f8500a3d347a40e853258aee0a42991d30907094c860b6819689b3090426c850aa63f06e425c531d8426046a98dc3c902414c662a382c904d6471e8e385daa60308b498052f3a5e6185a8bdc6b922f617c415692ef913e1f743fc92ef05a94c5e0e086cd09714c561db8412a627052c0e7531184564c2a987d303261b203c43c8502a6171d1c1c253098f22203a983c0f723214c161c282cf0fb22032981c74907094c0690c92ffa3ea074297ec8790fc54bee07b92e8a5f306b40e852f7816a037297ac81111514bce9758502a5e31e8c40752ef83f60d3a976c1af0d6e10bc25052eb90f2229a974c5fd23214b9e3039190a5cb17cc16b52e390a2206a970c6b709414b7e37292dd915e21ca96dd21925b31e3c08951d582da47521c3c375070d4b5e40792d590f24a32969c81d0f6d4b461e083d4a59f08fc8f552cd80ce01a411152cb8eda1eda964c54f0b554b1e12291eaa58b081444447938222185c3c988a8a4fb17ec20b527b8032027293ac549254949462fd861ea46f03a408952338bf6189a913d0530a92418a90ec73b099e4b0290dc4572035481e7fa9115058e42c2900c5d301923fda8efc8a30c2d47762fe82e2a3b70d3c8ecc80310f947563d08196a38b1b8c2a186e485bf0dec16f51bb898e49f28d2c4e9234946d61c491b485cb096c17251b18ce649ea2b7c2530add469e1bd9236a33b096c92851998712481a8c2c03323a913fe3a084fea2f71ce490e51738a8646ea8b0c54323892b0619d919892cb08a48b9490f89d649d246ec0352465236e36091de91b3243c4b243a7872a0e9a3b9c3730ee5235e4a48ac091ab0db490d43a387120e8a469c3892401232e01f9226919316ec8b048c58eb61892461c20d233922f63ac91dc916b0e2c8c248a5807a469a43dc25123b121be02191b090d700fc8ed42f184ae0bc2131c25104c50b561b982d4856b095415a42b384aa0aca409c23522f514062748500875f0e2c1d743b587160ed2191c371064509fe129827e84fb094c13e42d786e60b5a1f1c38d07c509a6128826884cb094413242f584ae0bd21c1c36d07050e061b6838086ff0db41bf439f87120e7a1cdc389073510f61c7843c87630e2c1d843b387160eca21dc38f087511061c78440894713ac251440789de101a3d9c8130f65204640988109007204c40147f390261fca3f2c8130fc91f6e40987da8f4b204c3d2479390261e4a102c87b04091eae43d87aa907f21ec41f480590f621aa3c8c87b0f211e8e43d87a2801b201400647c5900a1f123c4c8050f111e0640287808fdb20143f6476d90de1db2423c86f108d1e1e437878691472294451483d914a20f23f0c8a50fc11f6645287d890af22f442b485d917a2172457c8cb1191219e465886690ab232c42a47fb91961fea3ebc8cb0fad221646988848ee3234c3b8486591a6219242cc8d310b120e646988388ff3234c3fc47ef91a61fba44ec89d115d1fde44e87f6908b22d44224831916a20c23c2c8b50f0917d646285f49087231442147f5918a1fd243fc8c310fd1d8646187609097230c425471791b21c5a468c8dd0e2d226e46a87169113236c38b488791ae1c5a442c8d10e2d17d644d85f48a33221428c488391061462440c8810a3121fe43f85188f73222428c47b7910e1462102c7b704091ed63da82048f671ee410247af8f6608123b8c7af040900363b8800c8edb1db400647698ed200323b2c76500191d863b0800ca587014c95f434b86de0d2a1a6c36f06990d3e1b7834e894313ac250446d89da11b2238c4ed08e111be276846e88e713b4239440989de10221f0c38d07c10f961c683e487bf0e341ef443f871e10fa960c4e909fd13ee27484fa89fb13a427e529987224a6294ac4f325294a3611c928ca50b0a64942519789e6465a5dbc297176d0e1e1268386a497096c9254f5d87223d7292bc39124ad497612e925ca4ab0e5c92a5219846e48628b3c74922cd487e124921ea413192490451e7872a479a8d7c389235d09ae2a3826aa3df0e548f751d78716475a8d6c04f2359466e1bd919aa2fb135c8be42e386f60b8a174c37b05d1106627b84188573097415c42bd84ba0af215dc25d057512ce27984b2a57f0e441d343f5872a0fd21f7c39507dd0fb61ca83ec882713dc209441189ee104220bc4f7082d0cbe1bc832e86670de4199433586f20cd2223c397088d0d5e1bb83568527096c149428f84b60a3a14ac25b05290afe12e82be889f0e5c2274449872e1122146c25b0519120627a8480865b0de4196433186f20cc217fc25f05fd0b0612e82c087830e4c1e043f1872a0fc21f9c39507e511361cb844c897713cc25d44b789e612da25ac4f3096912e627984b88a1713c4285529387264a4a95ec55b23f949261cb9248a477097491d482d86f220b295dc05310694ae62fe8626a423)) (q (ReplayFast.packedGroup 6 0x15042dd86370f713bd67788ef5021a29f42178a80a96f01e470f94b506ee1ccc10f837906f6495c95f800f0022004c0168053009e0f3414a841723ee149429383f105820bfc6bb94b9090652daa5ec7030cd952ee19b833b191d29ee08683f914f552de39987210c4e52dc5418a8523f639d2a5cca7f296f043473a538990a2209a775c541271221ea74fc54b04d1364e8e880849b1313bc0788204945328a419c8a2a9a9311ac9218ea684c736e47758e451a9237ec74f838b04aa0b0c051805f025252dc1314d779b2635a46c18d7b1b12346c6b78d770716095c094805f015a21eca5bc76d0f8552d61bc837b2967160403a8294a34700f40c791a2a9631494a57c019052952b62e091e6a957006406b54a9808215349b0d3610741528e2a694a2a7374e6c0e754a78aa64b0aa52c56b075d528e020826729431f0ca4fc81d073d527630985d8a93712948f3549983da0daaa4bc1ed06ee0dd4a4ac70306d5524e23183a0a923070c367836aa91f15747ae548d8c7a19b2653c37706f204fc32482fe988f329c19d8c46a9171f944685489861e1ac2a43c37706f651d2a42c18f2481520e603833717dd52061bb837b26ed51fe317812928fe0bcc3f587e70f3622ac0a9833d0cb151fe19c833728fb054c94e8658a8f7028c06754798a8a46d2a3bc55928c951d605982b8a347054c8d1887aa8e715aca38c05f076951be095854b28db00f40a991a304d151ae2b59238a8d311d480854678aba519602492bea8c718bc32c546186f20deca2fc06b051951761b786b91109516e3a3933f846a4cfaa2cc81111a1515e020839b26be099aa2ac25d04b60b8aa29c75b258d191e3a985a50c41190e3238642a8a31ae43724263807a098aa27c759289b092c285544b84161f32a24c71b0e561882a23c67302da11ca9f6c23701d24fb428154458066152ca21c08528834744134543f80ba00d4042943da40a0e72a1dc67302da1d0411981930f3e1e8c42c88bf08e61a8c1d4858307a950e60e086cd096d4b7639d92dca86f03cc07a802aa6134c241c15435835a1ae41a653df849a4f7a9ccc237083a4e62a19c67902ea0c8aa18c24923d950be156937a81ff092407b80ff281a4642a15c4cf03a14d2e0b6867308e1487e3fd889aa3e30d9406e40ff86ca03fa3f9c503284a1fcc43e40ff849203dc90f80b328560b6c12e934b01fe47ac38d8359057e14bca16804323e150b68c0802b05f20cc2a15c35926c94d2e9a5921f016603dc1ac9365057e1494149800f01b94786059825d23c150a605980dca84f08b40d784c325ff4bfc96054178676505a8edc1ad045a4df435c91daa84b0cec0b586750645508e7fa82c920bd50867f382c920a1048e0918cd6a83f174c374541d830e1202a0dc233032d5066339869ea82f05aca075415827a04e4111541395f6133c554541182d605b4627540f8e824da61199368a81b1c748f5540b801e006406e53a189aa142a674c1010bf64e8254bcce9083a2a5a9d2c2bd0bfe4e92a04c41b1969501e3038103082d50161618de2a66b0ab499a5401869e50041c25303855a1af40d9930328070d3ca00c7fb10114ffe05993faa7fb4ef41cf53fb8b860af29fcc23926054fde5438cd9084233728f4c2290f221eac8f4478f81d208a420e937d0f1e044207fc0ff05160b9a3dac7b502214d7611b935d02254fd602e827ea7cb181c9f253f385c2086419a53f18b960afa9ebd3d7039d4fbe0bf832ca7db101c9f5c83d10ed477e26591dea5bb4b0496e86e2a64f1cec99353e9a5220b9a9f3c397072a12d29f2c10305cd4f8e1569220a7c3105491d92e68f271ce411485d301921e4a9efc75d0a154f7638c871d27b712e410987cca79747ac38d871d27954f663d681d0a7af1eac40052df8be209d43b951df8ba6108439d921925be21dc38891dea7ab14fc1cf53d38f5a1b8a9e8c36f0ff21dc41a6816505d60cc29e7c1af09414f363b38880a7930a0417182e10e564f229c2c409080e15ac9c283e4a7970a0417393c984320cca9e3c1b106994b9e08192e6a78b03343c4881ea7870ad402e93c18eda1f4a9dfc56d277b16349ddc767102d4ee603c93b784ea160c15353b5813204829d9c24126f14ec60279298a75f0114966802aa75b0edc20853aba5ba4b029d4c21302414e9e3d0880b07054e962e687cca747217443a53a18776105a9cfc86710e54e761c281d127371eac407539981d204429cbd35f074113663a784d8a72b1d649a653938c4a02cc2fb82bc8ed321644388502836f05a40b382f30fd21da20dac1b5036e00aa3dac5eb0f694e2e2f880e710e221dc3ee85eb114648849c58110a7231a0c39a538f8be6101a321c6430e694e362f982d4a7170b1c30b53898b1a4e1e3b387bca70b1dbc3db53838e7a0e129c0c5a725514dfe0738110a6fb133c39d8500a6f706b435c834ea6f31d6428553778b860aea8c3c4f5230d4dd63ad8626a6e722bc4045371855a0d3a9b7c83f11114db6443885d08e54dae3ae92c6a6d3140c9598196a5bf1d1496f9218919f1d1c467536780f209d4151536585c20b9c30082bea6c706b40e887a910e613f29b0c26926bf1f1440f535d8f1e140a9adc7dd0f154d1604a8243268a4d6610c81a8a6af0e0c9788196a6ab03c42045353899e4c029a8c6cd09754d3e2fe934d8b4e) (ReplayFast.packedGroup 6 0x11642318db31e9a3d0c79885510c7a1ab433683690e023b147a38319058a2f9c5f48b2f17de0d141158743273936ce22c8e87297a39ea3dfcdcf1b92525c6ec82630f7e15c41e38db28baf175c6d247bf8a9a01041c4826304a618bc22b82691b861eec43f85ad0b76526c6dc45d788be118c2eb81ed1d01175e131854d008209a43df889906ee0de41ba836b0d9e3a4438187011d8a3d1c18c82c50b6a175c5f38be9165e18441a28e4b84564e726d1d48706ee0dd46d1845f08c6392c72a949583da5252a6bc04301b93d5e3808f56a93304b4a4c54cb8a9a515aa4cc637087d36266c488889eaf155c773c5c10bd139463a18e1b8d3e0e0c70ac8111181382e3f687b89c0b1d0c1c14dfba546196a6f8c51d0a5a19b26f4c499087d2ace0c78ab29b37144c1794d6f9ca20c046b783051c3535be7288ca7060238143168ee71ade37c422b8de91eae366c1bb837905fe04946fd8659007e37b470587992996054a705c81b235d37ee01f8457254537a66538e0508ae18b4296851f293238546f494d70cb622ac425843f092e479c6fd8499299a382aa6bc52d0a3e1b3c2f44de99bd2535aa4cd49929af0c0c6cd5499994e381422b862d29ae22c432d86cf06ee0dd436e94991c15535e40e91aea9ab063c5d14ee79ca23b9c2a483011be13b9e72883050602386a728ce510a9a152c77354d38b6a1762a68c04104d1533e00c80d8a927004c01080d6a8870174a214e519cc601041818ca72926370c1828e511bb1524e7318041194e09a43e1881d2926528422c83051e7d533638285e8a9970de41ba8c4386760cf462154c988c64d82a63c05d1e15531602e818f00fd3b0622b8ec0a9871a5c32c4ee7860a3b9a8b0c5b522c152d624c83e49aaf017c6ab51958ad64626309858a9e4b033c26491949df7020c70fd23f0b1538463d988632695355e1fc83b29a9f15ac2c54d25a3120f8a690c63d2485098e70f837906f6098c690923d05320a6c7088d4f1aae3bec02080351a493bee1bc837b247a0a64792854d06f20dec91e829b04d21f0c40e88d31a6137d60f380dc9aaf353c70883111dcd353e7088e5f1cc60de41bd923d053615dc14a801b00ae0a64a5a8df51b4a01042a682690f8620741d0845f08b2530c77d818f1a9e355aa61c37706f2329c17f863f1e7d3bee020854d04d21f0c3bf845f1df611647588d4f9a9e52f618a93cd8aa24f3277dcefb1dea355a6fac37906f648f414d8299296a37d46928d9b1c3600d40c785511dea1df43cc8de902a6117c22c8e0b1c0a4f36356863d297937a6094812b1bd2329c7024e119cc60de41bd923d05323842785c035074248140414ef18a925282708cde30a92393a690c2631c3e34847084ee190521eda6a1c1ad24f134867438ee11cc6397ca5a8f0b1a86348274dc62f2799359619d833d17d1350e01a8e691dea063c1868da49a430c3c74d8d651de2530c74d8d432472224440e83a108c63482a61ce9b007e34861868d209e171e044498e9b1e1600d401f8d431a420c4c77892389e1752d41878781103e0e84a618f0b08c60c346d954c38f02397c449946b0d2e3a42a60c5250bd152fe00780dea97300d43c0881f073d52c61bb837906f63d5615d94b105713b86a5c8ee10a920c3c7aa54bb8efe3bd2a5cc53f0a7a0c3c7734e9b852e5182708c2631d3638442a0853f1be13846770854d1c2152de29285e0907b20f442f54a180824d8294fc5570cda14b42f04e9b84c63a6a8fbc51b0a4a17927abc37706f204cc17f4f5182da5064795d1a103253c961888e1a9e3b155c37f866c9e33227432c4f05894a111a780c463253d3a8e0208ea304d13bd602f80849de3359434b8d3a9d6300f40c794429d5f18f48084e9b9d36398a751c7bd0ece51aa74dce4f1bc5394622b93609c9f0104722d4a104d1390e02f818f010938f60f680d6819b028c0664e018ec6358640a839e9a8752d41bc837b0aca15ac14a806b1a8535263e1881d11a534de2e680bf058134b63e2887a84cb218444442639c3e52d41bb837906f6098c28d85390a3a147c2b085530aba156414a80570032006c03582c105fe09946968f0b1eaa3ad470d8f571caa0e2c2b58257006616d416282670f761d8c43f83b50c6e11ac9218f3e9a5b0ddc1bc82ff06f60b046968e9b1bd23abc71e8eb1071615ac12880330b6a0b1413387bb0ec621fc1da862d1a9134b61bb837b05821ccc10f8d371a5a38447a88e4f006616d420b8f2b04d20fc43dd8f1910420fe405683e29a5b0e2c317825706ee0dec160856b1ac21d8c43f8d2d116a39441fb85b307e239126b0c7bb1116162c6ae8e150c2638026aec03310f534b62b5838b1a5934de1bb837b05823c047788df51e0a390c30980330b6a0b1443d87bf11321762696c76310fe22d42dd85b507ee0fc478e42659aca35846a18d5d1a4a34b469b85b5071615ac12882c50c5e21fc3dd82649c8f4e1c2c5426384c60f3c6984dbf8b760f8a6bbcaf914f752ec62a472980264afa131ce1f296a1ccc10f837906f6105c13192bf001e004414a852507e1098e70f94b5043e1ccc20b83cd296e11ac03c872906ee08541bc837b24ae4afc0078011002600b4029804f052a47dc29285270aca0b0417f92431aee12ec13180a5071a3bd402f8a7b1b7e42dc7958f251c02391c751812b001a))) (q (q (ReplayFast.packedGroup 6 0x212c4558658893f127c24e92c4947f13d427b8e3725263c324ecc17313b200ec01780391dbe356c707856128c927667a78f931e6a18b4745853d1e2e02947568a3f1dfe3b7c22b84f509e613dc65c8cbb19560e8421b83d913b2205277fc05325313ab67c98f351d161cc438f84f509e63d2c794861f0c263344664842f197d28fe12882571c1e0c1c756472789ea13dc2b6856b1c624a4c77f41739d1628fc95d8f2102e61c9c76f49d990420e34a6683e28e4f00ec745853f1f063cd4052838d09ea13cc27b8727197232ec65589d9074210d421b83d9102a53363b0887f00ae0eb4a6e4b7190423582393cf831e6a1c9c27a84f3182210bc60747278626383c16482c31e96536472641739e4202947c1872729d614fc01d817329b60e7c40f88190f122dc479d855729be033c1898e090586533472454df89e213cc26394e8a9b73e0ca6f94db1e7505ce2288172a9d73e0c39384f109e63b6c24c8173199e132c66a87011dca304418982c91be54bae2e185e29e4b4bac30b4f219f063c4c78b8ed508a23c9479094db89e213cc65d8cbd09821c046614f259f063c4c78b8ed508a2536c6064b7190621e147924a3f9f06030c110820f042e13cc6e68dbd03de371c24c94eb16e211446d894671a46370408d810d147d53ae6de8dcd1f06371c24c872702e613c427994e9899a333aa73c54129cb00e413354e389325262a70c7670b11537e01d83a1102a207c40c88210f123c9644c8f24a9bb15949068efea9b70b241898dfe9e4b02942d981c707ca3c9416483131c113c960528f24a9b3155ca66c7011e85530634d94bd9176221a270c4f109e61bfc27054b58e06136aa4bc0650ae20ecaa4ac4492492006c293920c951b13d427984f7151a10bc5475487a4da1a8aa0ec4f109e607b426e539d8a3e1ca23b5c76b10354e3628d94c0a70f15245d1531d8932114465d52ab821a0fe4547529d8186083c10b84f30286072c0f7849908aa2dc291ac6ff09e213cc26d4f798d9e3de2914c72702e545861639160889f13d427984f707de0fb4010852d089d36a66d4881ea39b13cc27b80bf0b9a0fd28e5c70309c1471e08683f9145d053e09592ab029d2c2627984f707de0fb4008851d257d2bf620d8af681df13c427b8b0715fa106c58440eb81d603bc3b051bd91761a8a8d4c4f509e63dea8b9c153253a196a7e7c33106660bec7e6c2890a6d3f2e078938c9f9313cc27881eb09b93f0e398871f0c4d3efe3a2842124323ef697586189f2b4dcc3714f9389ea13cc7bf4f838c7a49227bfc13508913dee1cb92089ef307ac26f4f6f9b0e4a4c6ba4f4d89e613dc7a3c5c107d93b1627884f30e0a136a6d1c6350d720bd26aac25b04b20a82427c4e90996194427f926d0d3d20de9dd858a892f5054921443d840e4c720e3c0a52969018603081c6880b46f4a4e43a5879a0aa20e3c05300923d9a0b9c42d097a05ca030c4051d8a125c02a804900c200b41d281c7087a3de405287051e863dbc2dd8f7b109e20dc1f183f907863dda427c79d2351125e02a804900c20e940e3843d1ef2029422d862d0256070c3828f4309c63dbc24b85bb087e213c41883e4887b1704a6641c7809201540308d2908b60e94008842d1efe072c21e81c71aaa0fcc8be8b5c9aab3dfc2168f79093232ec459c6c30965071e7bf842d038d10f67bf842d0bd2071e2df85c11ef205ce25984991975018622d862d02560e94024802d04a2152c6d1806123521e543cc879b10961f04458843f114a196c16186cf0bd2170c2e08f9509323e4a030cda30a96094422d862d0ba204ac1d28049005a00441c781c7038a072c6ac8d5511663d0c7ca82c3014622943dd87c110961d8444e843d087e05cc32d86590d6e1cdc37288cd078608140308fbc9e87170c2f448b38396152c12886cf0cb622cc3e288a505863e54798c5c306c20afa6d1c02d1b453a7e2e185e49b473a7c2a5845b0c5a04ac6d14ec580923eaa75ac54104cd3aae2e083f0880b0f34024802d1d56116c202805500923e0c7c08eb50c263dea75ac623197d101622d862d0256152c2028fcb04d61eec3e187c110961e6c44e843f235245cc32d84970386472c7e44405880a3ea26d1c7bb0f861f04425879b113a10fc8d491cd0cb5214e2e683f2880b152c22d862d025609ac6d188530f761f0c3e0843d087e20843cd889d09da05b424b91a922e6196c32c81c3038e071436786d70da21a5c348819709c61e7c6aa8865110a1dc425184051a593aae0248055005a3f3c7e68f8505923f0c1e18fbf0a7646549c382669cab062c24a4dd989b606e42724dd38ada017413e4d2d814a16cc1f148539a5a214a6e7c56b00be0eca6abc56b1aad372621f93891169370e2da82c7246936e62b693f49b6715ac2c64da98f3a054a6d1d22904d5360e345941c9afb008406e4d698a9a534268dc8b70d45175e2eb8e6297df008406c47bf8a9618bc13482f30fce1eea2ebcde31ade098c020854d0bae35ec6b481290f7e35f25f4d383165f1dc440347bf863209a43dd87c70fce0bcc289827f00ba019468d83c91b05175e1bb83752952175c6d4845f08c63aaca4a8eb48baf52a42a680411b46175c3df845f08ba11446e78dd91b86154431e86ad0cda1b3c3808dd3058a16d48e382688f7f52a46d185d704c60ddc1bc83750f7e) (ReplayFast.packedGroup 6 0x3d340678da6875b184c08683e4819f0fbc1d68063080a3a2c8e68ddf086e383c0678b091be5033e2da82c7014614ec1c4803b089e38747c98e0908a248ac40a881f1032212c3c488990616033c2ed8deb0992526221bd1cd1bbe2c242368df2880b3a2c1f78063161210dc7c991cd080a145c2db846d1c9116de8e6862d039211b472b45179f263b6c31681c91dd110167c9853b239a145c720876f1db6095416385b5071e101476b4517a39a11b428b8e3f0d2e16da236c03b0a760e7c2da82c7014600ec23645178a76145c0e48e568ad34eec91c45179f2639241c484f109e6115c915881b113a3de432a443796123a2c29d91cd086e145c7268e4107123e4c72484512456206c44e85b90c5a15a22dcd1cd0b6f0c4c72b45698dba195228bcb091cce3a2c5848f930a2e16e429d85690b6e0c4c7a08637060e3ada2dcce8b0ada15ac1898a3e8b6f00ec1c485b5058e0954441887f112a1e1440a947b09a248aa28bc5b504aa14ec28b8389089e1c9c79a84570c5a4b4c91545178b6a0b1c12a853b1db61dbc28b8ede886f2c24745853b239a3e4c18984371c823b6c3b78edf1dd2095416385b50a2f0e3c36e862d112910de8e683d7086e395c34b8e3e886f145c2b485b5058e028c01d853b09e2139c27984f7236a10dc1cf86db0daa19c440a881f10321f3c3c488991b860acca3d80cd293a17641b784c9099e039c3068cf126de4e3a2b4c3131e9d145e163803b1f26113c79a862d086d113e1c4845d22c246cc91544378b6a095429d8389073e205440c887f113216142ec43ef80c63a2c1f7853f16123b921f7ce8b00c6375c2278f3b239a394c1ec84f309ee0fb42d68b091dca00ec6b0825507dd0eb60318e8b0a2e0eb46eb83d9086e113c79d43d989ea13dc2b6856b07b110de21b854104a213cc27b83ef0b5a0fb221bd1cd0ad21eeca7343ef871e21fc31b862d1d660c2c7ac43ad8b6e16d40518063239a145c2b480391d16150412884f309ee113c1f783ed1cfe0064292920d1cda15ac1c784f509e613dc6088c0b181e10dc1d68435259516de03191cd1c7515a616482c31ca5145e7a680628a2b158492b43e589ea13cc1f2449f87f2525a236c4f109e6207c40c878908d9018e6d38fc900c51276a70881688db226406785db038610fe36784de87cb2a5454d842f15310f6678492931c6907260f584f109e6472a0e3c5c3057d05ce2b6856b1bba4a4c6fc416f84721d2496b8382821713c427994b480c7030c74584f5041e085c27384f702e6071c6e68dbd1a1e07bc6ed838d014a14f40e48db1007611741d08815103e205c3e388210f021e243b3826500c60f9428b85b70b720f646db929307923684691805d02161d8491c808504fe05bc34886970d2a22ac0c943d99bb637346d8845d0a7a00ec1d0881510420294061820f042e07bc03183e107f23702031c26508ba14f401d83a11036227440a8763071a343c27a84e709e6126424e8dc7072e48246d582570c5e518c348869510fe16dc1ec888910c210fc236847100c60eca21fc4f109ea13dc67684c316d5099627a84f70ada15ac6d092931b6d072674581c91b8e12646e080c30442083c27984f707860f3c6db8d2302364aaa0e4c391014a0e3427a84f3241236ac924844904ae149c28f8125003651949068d231b6e370401783f900be1d944118dce838f05cc061822109e2083c27984f713b2071c7c981c907860f3c08d82651e4e3be46a983f9021a2a2c54884bf151d09960b989d9038e072413284531e5e030c110820f07860f3c786811b1ace09f61fc810d151909960b989d9245207267458f2304ca1e7c0e442658e3e1cb435841c99e463e4c78984530186088427884f5041e13dc24a8cfd1e1e069408d8a96838f27640b98e8b1f2615a41c4853f007610fc0e38f131e46114431683a1102a072443f825104ae37fc1838ea0839313d427b856d0ad638ac9498eee838f00ec745853f07123e4c27a84e709ee02940e38d151e82145422e88dd0392205440f88170ec61f1c41087810f121d9c1f283e3021612741328ef9252638bc2b6805d1b7209f4a1f858d0b1619d42f8816b0d2a127a132c56b00be100413283b4838f00ec22881c703420e8228ace8b0a7e3e4c7a08d5308ba0f241d08ef9102a208441983e2887f10fc28a483387f23c9a28acf931cfd09962c680850d221a54132934a839314fc02c81091e15042e01d81c90216032a21fc173087e3c8c4ec85691d16145441948ab8f4a2342419c03b0a7e11441d0881b113a19643cfc6971d7910fe4ec81730ad200ec745853f08a20e8440a884b29c610fc75b83071c3a207c3e2803b10f510fe28a817313b215a4228803b1d1614fc1d088151096126421f843b02e2002c41080a507c2206c44e879f0cb214fc1d0881f0f021a5c419818b010a34f2419c69709e213cc667943b15e51e7e27884f300f2069432c86910d2e333c579940f032a0fe43cf885908e51ede20e80e926b915a67458ed51dd215a434b8eb88edf13d427b856d0ad6389c9498ed08db30ea41ea45699dd23e4c76d84530c5a3a2c29e8d1109ce22ac6f982510ad21444369c659111a22b22b4c453093218b429e838d038e20cc3b7889d10a21edc32a843b087e159c2b4856b0da61b640b8936c915714f445583071d3122ae229862d29c6)) (q (ReplayFast.packedGroup 6 0xf6c29f83a1102e1d9c0c5924d0d1e51aa1eec58f1c5e146413e86db09e613dc1fa94671a5638b40188b091c560fe41ee8ce50a76126471a8ec51c610f7602f838b02e613d427984f707f227d46718ce51b9e10d44158823001a0f7444043f58b1e38bc13e86db071605cc27b8e370a7a18b47168b091c560fe44fa83cf1a560fd46e785ad1dc10fd601886db00be163c717862d0a7a146413e838b02e613cc27b89f51b9e33944158823001a220404f83dd07ea38aa2c7c1430b06163c71383cf1f061a422c7c4f50a3209f4278853f07b63e0c9248e370c564a945d1868f1ca9146627a84f3025604a47178f7b1c450f6e01f8041019e37721ecc251114a484c464427d87b63e0c1ec827d0db614642c78edb08aa1e7c76f458f9f0600f42a084590e5114661ec803d0a8239141ed8f8307b200f42a0827d02e608743968e271db6115476f82690f7a1d9c414868f0b1e0cc42c58ed70c7e184c28c48298f7a1d9c2a081730b19163e035817309e213d424a809b0b163b5c14986130a4e146678e8ee487b70f64130827d028613d427983db1dd2116c76d839724120c521edc3d9007a1504128827d02861b6c1c5817309e213d427984f708c6117c9328f4f1c6e0e5c904844924923adc09280210036149c315852d07ea3c8c28c82f3062e0a4c751868f092a0f6c04d8d6687b71504128838b00be09a43dd87630ec221fc1ed8dce8a331fa428c85b31d8a3d621ecc27d0b0620a41ec858f1be6118c70e458f8286087427a872d09e620cc713858f1db520ce0a1821d09ea1cb4279846324ca38dc2c7c3972412492434883310a4e163a1ecc82904fa1b6c7c18edb1c1238bc29f803f0abe0f64394cec30286354c92c8728905309f436d845908aa116c6f98e271dd23b7c393879f8f3e14ec91a8ee48f3f3504018814324b23ae4394d24d031e1a3c92047278abe0f6213ec6db0e4e158428f92490aba20cca0e83cf04f91c9ea3286db09ea13cc92b879f1eba09f4394844884fb09f46a9845b0216359a13ec1431eb62c24110820f0e4e35cc6ff8e09023609f470147278a821c9ca208ef48e4f15040b9818b04d21ef43b387270b191e7e414879f08aa38246a98f270066017c4418085031e3b0a441c7790ec6373c1fc8b091e251e7e0b984f109e6383c79a8d5b1e52150402f879f0ef21e043b188931b9e0ed42c5842f0836333a419c8331e9e116c79a483388c211547a0482989ea13cc27b8f8308924924010852d07ea20cc2308e1d1ace3c8c4148f2e9067383c6ad8f291e2e20a61fc8d5d1b9e1fde41487c28f3f3b1c6ad87858062390a348c71f09e213d439692590d211dbe27a84f329291c9e347924c8db713d427b8e6d2526388234ac5ad0b66101471546718a82468c0058eb08cab391c134444f86d2036a1ecc297008e037a1d6c3111b4d0c6e01f83a1102a1f9c09482f3284a2e8a132c1e909b905ce2b6856b0ce2143418d91a904ca1a541ec844f031e16dc09586550ede0f0c77983ad23460c240b943ad878615b42b58695006214341d68173291e09a46c387c3021a1dfc044465582561164a6a45b789ea13dc71792931df1113e1ec85b706350f662b6856b0ce2099434a831b235214342b28583147e1a5c3c28063019e369c32a8173089e00cc0c582690db61f0c3e083d90efe22749d887270fee1dbc22b8ef88f0b1c7c39685830d6209941a0c4f109ea050c92c849484cb0c6c8d4856d0ad619c4286851307923be43c2826506821e7c4198a3f0d2e0f3c952876e90670c6c8d4856b07923be43c282650f3e0d0428683cf0ede4e5c1a0850d061209a40b947f78a1a144ca61479f8ad615b422c845b0ede519c51f4785834a113a1a0c03f079e1dba18dc56d0ad619c42b2821d0e5a0cc43c28265068238a418d803d006205cc6a3858f852e492a18dc785063605cc3cf871f0e5a160ca44924c875b15ac7c18ef90ada1a5439882210e3e083c2c184590ede0154a4792991de6361c08d83d90c3e0eb21a0c56d0a1a159427a84f309ee4a4c90683c91c4634ac1e1801b0252063c3b78ba308b21124717431b8f0a09942b6856b0ce214342b284f509ee09a43e1877f06364a4c1e48d2b031e1c9a18dc56d0ad619c428682690f7a1d9c3e087f70f8620743bf879b0f761f9c3c2879f04ca144c2738d131d3a04a417a82f3063620cc34a818f029a49340d6868f0b1e0d040448eb10e8e08ac0728b2f070920ce28683cf073e1dba3cfc21d0e5a0cc42b5856d0aca49641e48e290136492a3c2c21d0e5a0cc42b6856b0a1a15942c18143019e05cc227818b034a1a5401982690f861dfc3938e29010a015c15482928e4f483402b80848d2b13d427b8d47252634aa227c5830286033c0b9844f0d291b6e2b5850d04d21f0c3de881d0ece163c30986db0ede0f0c77946db8a1a0e7a34ac5830e3e13c427a872d0d231ac424a467189ea13dc75d92931c49195627a84f71edd176e296851f0bd105ce27a84f702e517666d380cf00c63a2c2798f93089e38246b994ad257648d46ff8df31c1e14fc228839b102a212ca7185b71bd516e605982bc8b6f0c2c6d345178f0220aa227cda7089e4aec733444f889e3a2a236d2bb1b4d113e2a08e4e886f01041cf440589e613dc05a83f487df07a427884f309b90f960d2924c819f0c346d3406380c6) (q (ReplayFast.packedGroup 6 0x29629b2c0b705794d8625d8211090149de119816b24ed1eb63d681ce9e1305b4784535d801e006411e80dc8db301e436c5357a75651429a2c09905514c362cd8622a56f4cbc95b52ed89ae4c7a96bcf2b0d3d4b4e1a882baa5571d0428152a5883a302a94ec0210036041294ccc130906303a93bd2b509f949960c38334a4af13e454c5235a65e3b1c1ea522b812e3d32914c17508e1484e38293dea41b49dc2805209a3ea4b0228bc05f28e6145c04151cd86ce179a8e5c71d0e561ac28dec42f08e131ae19e833718d546d614082a0a36705ac19051a381061d963bd8764a33b12e425981bd248546562ad854f055146262419292a2fb1d043f9c2330fe545863a285029f9305ac0c94d438296350a7e1c4d309713de63f883229ca7394c1114f758ad63baa7b7c04107413d6e02f8e371a9d3d6609781889e9f19d419d86a29e9b03e49534f4b876e18227a0c74926d13cee09d82229e6b106ca0b4f298da222120f9c19723421a7a0eac1870665074e33585628333074c0f881d4832b06640f981949e4707e40e74f21918e1b8278bc4cf1a2a47d40ea4f1388c6532a038d29300e20b82787c7431e113c361808330974301cc1494abf957e2ed419b8ba09e1308c49ab4ef9816a0362777c0431ce13b9665f85d319853b7e2e98c909daf19d4a2c48a9899e05ba3edc7db11513b560e083569d8f01d41484ec5a40a022275ec5d317913ade02e8e2a9d6708c47244e538426394c1704ead8ef2020a751c67502d64b12750c7410466140a74ec1e701b539e60b593689ce302c40ed80dc9cdb0ce45624e3f8496147428d920b1c7d395e0188f749ca70d4c05d93649c9b0d4c15f4e49870646f44054e47a56a140a722c56d0b1538ee11c8e3a9c872e045c6833b1561390610c81189c7f048407c86089c771d2498691669c6f48fc0414e35849247aa719d1eb03c6036a718c1ed01b538be14093329c5b19d43514e2b806a52e40414e2981ee0b82713c0f7047a0482712c04301b1388e01f84630c5e49d2710c16d26d1383e317812905e937a641b839e9bbf04a413e4ddd910a22dc34f4ddb8a7e53526ebcf83092d373629e94c29b8f14ec8c4484f8e6e213a6e1c41d27d936f629f8ea29b63508c88a4dab8e72507a6d0c22d2855363ea30919c919315cc4644833845a20ca6c3c03d04d1072e22a81ca9aeb14fc9574d618a7646526adc2450351353611a937e9a93131c97644ff89d213fa21bc54d086d0ace16382b29a8f1d6c8f548ad830622b269cc0331d6934d612093a09a5708ac9c14d15845a4df2689c389245523761c488dc917b0dd445e49f5808e27d2688c143019d343e07c927c99cb13cc8be43db87b638ca608c2070426047a597c53f11a52c5602792f69537153422f945695332eec20e8bc28567028c2da82b2952f4d9415c4a95897e4a32548c53f29a12a3e2b985750e690c8633a8320951b13549d94a8b816602bc8c844098a024fac20449f5853a480a4ecc1b9096d23262de854f0a6d22b61438332915708f407a8222914b13dc07c8222910708c40c9488184b60e4c2c091f29067130c9604829845608d41188a228f3f17fc29b47698ba61ce430b47298c7e19b2393c0b3057d1a563ab92c68ce3092c08f45d984764d1404a80d301a245fc0d4458f84564be228cc339066e2c52270c741283112661fc8cb288db4e7422443ad8a7a1a5ca42427d8c5e0bca132c74104661da49a541cb825637a2077c1cb1cce11b4132827d0aba519c07783ad1c0619c475f43ad84fa1b6c110820f1eba046c1d683f9161239c21d6c17309e213dc6e78ce715161d8c0868421111635cc2a0858a84cb11b47c194671aa6157495f804f1a3e042c5848d5b253a3532077c583019e050c13e826528ce49647e180ef075a34d21facbcb17aa106c5eb43ad819e063c73040ef81de39e2132c0cf04fa072c7c183db0db63b6c09587271a8200c475c818f1c861df43cc815283970eb418783f504ca14fc13e803f02560e8440f879d0f8a09a40aa84f109e6070c8e58d730396383a21ac35106610fd61328f8307ea363a202d41910b222da1fac58300c600dc29f827d0742207c3e2803704d20c3c70442659f0639fc1d6830f04ca14fc279827d007e04ac1d08815103e212c3ce87c502aa070c1fa94ad09c209a46ff8e0f29c60c146f543f584d238621eec741284d099636d853f04ca033c13e803f0742205c3b391951cf1099636d82650a7e528429f839b102e1d9c8ca8e0284cb1b6c13e84511b4e099427884f3006a01046948e0f07ca07a433384de84cb114429f838b02e60f74132876307ea21fc1288257061637aa1fac53f02e610c431b83b500be0c2c69c8deb07ca1a3c751426589e213cc3dd826904ca383a1eec53f0b5a16cc2028dff1d4609a43478d4907ca35321edc6db071605cc2c183dd00c6033c6d38d751bba3e4c12885411c5e0fd421a830b1c4618dc24c8e2707b617641348e350f761a5443f44998b060f746d380631aea3e4c71783f5291e10d671b8453283a38c21fac3f507ba033c6ee8541086a389c1ed9360886b160c1ee80cf00c635d4398871f2762519c716861f1c6a0a943098bd687eb160c1ee80cf1bba150436d871f0e5a38dc3588e250d2e3a8c71383cf054a2f621eec27d0a320f74713853f174609f436d83dd1c4e) (ReplayFast.packedGroup 6 0x1e9ea4a811d0e3a38d4125850b09a60484a8a84bd01c203d42418e3f0b060d84061872b01ba09b414f82752a120cc417585ed0f4e323c5a68b548f4f1e9c59b88590e8e2a945a94e6d955a203a3bbd0dd1f421ddc75b90909a8708b49b14c818fba3f2a63ec4c31975310612c826d00552dfe19d8c40968f35947368ad08f4f08ac3d38743070a392c40381af035a1f745a34b37966e2dfa3d3c22b18fa502472587a70e121d1c3fc8c80955f0ceca614aa395462aba5a8cc8b191e2b8c6428b551a8631ba556d25f16a22bd465e814b155931fe3ff87e11f952de6a90951e96eb497c66c4b51a4be2d8a5a7c7432a8e0e0a5a6cc8515c631bc6448c87029646ea5a5c7330e622cf6a0a844890b31d0c42c8aa5954a08c45544b378e860db45bc8b3d166e2dd45a884eb0d7a4cd4339921e954b0e14407880516ba2d844878b5e90b31d0c5528b4d169e2d2c19e885895470cf45514ae1802a008c06e4adb8f5a2b843a183848a33146463f833d15b5559682184572069200e4018862a9d71c9439594eaaac71d1c1c14c618ce63182ab0c339067a2b5aaaccff50d2e3fe29a2d55909294bce9a285bd0bfa4bca879d0f321ba43f498e90fe8c2f1d1c30b534586d24d142ef861b0b7a1cac04c82a9292a047413693eb01ba3f3400c9509054d557e8719117221243dc876845707f232aa90dd21b2045557663283371625556e2d4954caab34d8426e55578266058aaaad49b09014d162de92f38bca09bc2a793449e4b1d1497944fd9e4a13f2aa9c239261f1d24987555190220e12aa7c7470c29553638e872b2a97199c35854e78e8e185497a930a9f9f1d0c34786750a32386a7e6d4411f9d3c8ea20818703aa4eac7e64aad8e862ab419e8f22985306a4a8a94e695c31eb49fc930b1a192ab643c87ab25822b849418aac968f0b5c61447adaa4208c41158aac8dcb1ae40d686e489431adc0d784c909411b963d686e4955f2d1c19b8aaea81331f40e84c7f8a32319a5bed40919b9163e5be858f18fd3d2e2bc8f4aaa93194426592dcaa8f38543505545883a2bb2aa1c06504fd4c4e2689312aa83135498f553f8f3a224aa98c7432a6153c6a788c90aa7b3854a0c4a398462089c51c52ab846e4aaaa9dc4bb09b9521e3a09486aa730f4c14f4ae9827e113253ccc89085e321a535c15d2489299633a833915d128d62108c8c945328d4514833d0676299251aca79146a0cdc53544098e761022a9bc2070a152166217885894d319cc5344077877601daa9ad1eb04120ccaa99c2fb0c9552ae00794aaa6c31c94395936095472a9c19c8aa2aa631cdc6525357899e4d5a2f0c5570bc154be14b83328a5714ac2988608aa5b0cc4a84829eaa5704d40b155298ab20f5271fd3a9292a0474399824b1c7e120c09088a51eba03d41ea95278af20f02a92c413076e1252724c0f9082531ae3a0874319412166339885926952ba63a18e4895bb2b7419c8ae8988f31ac62355238a8e3ac2759c7431d65548611c822d04662a9a456c8ad285939061048e40aa37146ca8d5231a4620a9a640c34d190152561049494aa3f2b9c1138b56aa3b3234645841b1905546e28e860898c319d46304c7d835e06b463e551980be545e2a28e2aa91f14a4a4755098e661c94398871d2a1117162e283f0aa2b1ccc3989513816202bc1115257a4ae2922729c7330e620b6c16e8e52a36f1ccc39894f926ca46daa88c00f00220412a87c5c7057954361ea848b0781542e05d8222aa13491c14a550781ee4a9aa71d17f29c600aaa82c30f0e0d3c5e1168f16a85719cca1551bb8ce646ea9d4c2072751540e04c94dcaa03012c06e94ff8042058a9a4c33b269149b6104926ca9eb0cf4a7a54fd867a5332a7dc42f2875482607c93b4a34b130c0d791a49b43133c9048da0a9f3171c15d54f790c2203aa7ac14b098e3c8aa79c5fd27d93cae79586a2a9e3132464453498e6e089c0a58651298547661139348869708b40d6916123b20d2aa77c301055153b619d8c3ea9d7198c32547f386761fcaa43d2ab0ce6521a9f9c25d04b6097c9f954e980960372a73c15f01b9538e0ac81a8a9c3096c12c829ea9bb169c15454db846e107428145d982ba176246ac22b11aa385495954d987a60472a68c5270a5a1822791c2271e460e0aa66c14b0462134446a8f239016203c3d087ab1e45530e0b5867525ad52d61cb83931b0625faa50d1fd01be011c08e549d867a2ffaa4cc331065e060c148549584320482936c219023d1fce11992ab24da1fca6c4c16b0cea36223f9c7410fe5523e2978608a91308cc427548582964b5aa41c08328b31dfc3f5545781320a9aa20c25b04be0cba791cf23032550ee9a5846710aa216aa15d45d0d72509e46386e2a84b219c44d541f8ae616aaa07c80f0f564a0a9f6c5bd0bc91e7e301879ea5671cdc328869e832313340a584fd256606429f5c017004a03728d0d1a111054f2e14082fb065d35966b29482a777097c1cb86490a6d38b618782a893134f2c461c28111851fce3f99417277238b24c2c985131214da9d5c2fb06614e8617d9342a56b08cc0a592b5172d346e35e81b30941216642c8d1a8e17097412d8e288d4b110c26e46a18d4a1c2c350539d8ce61a8a9cbc6b9271f1944371537f820a088a9bec22d14714dbe04b811ca6db132c60c52a5a54a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c8825171808e4c3288fc3d30c4542ce8b8911f21660b0c7fb54c99816304c20d8c14a98f284450b842f141551e6aaf840b0c2632fa9a2d02921ca197488c5335a20a437432e9020a63b153c2f253198cd61792951c19725e20dfa931c06b0b1d486e392872b0902084425b4e4f8a9a393a32ec549007e118c951865c8817102c90d9262a61b156c06f52f5a2122f12965d2cb2056117480d52cb88c2117c87352958e0a142a5cec33917393d4639f8f50823303dc08c52738af60a3a879d0f32ac513f63a284fca4d7150402f91baa46b2adc5d683371731489e5e38bad06722e628e9cb8515620cf45c6512ba14641447f385b52631447e8b882c5216544265e1841b177543ce97a954e8c2f4c2c97a86169b7f02b46df4b298a964bca593d2951d55233e1b48b270f5a2f1479288cf1765125e3998731092d072e0e5811c964f2a7c5938b29164608cc20d8f24a12b15649f6507f80ca4b2a807ccbf197a106c6554fc78a924202614cab7178e0cf45d641cb83963f1c31185a30a564c348fe949506ce041c395900f23a60ccc46b8a6b1851403e29581cb292a4ea42fe90950b1d3f1e0e5852b257a4ea4a4a9095276252541b3861b0bfa17ec2fc852b020e1cac91a83d507263f1c83f95270912403c46b90d30a82414284ac7330e6222aca05507fa54e03d4a864fc7866a097c17d92969f7704ac22c8ba29ed7115c93a4f4b8a9644622bcc7250e5615ec149858f2a6618120e5c1cb1eba15e2556c5450a7e41fa3bbc5410a8e15348a145798a56072c2bc8667283e44243958367060a0c44879458f8af60a422bcc3690af2540412193348af315e424687250e3a44241b383690e0e1374244868f039614ac8fe93eb15c2502c88f84bd06c235f4083872b0b1e0f1c3d3844b275252548e984bb066602d417f80dd0c5600b43bb8f9b1f562ab493a47779c7e2ba47e391bb2016102c7a5458f8eee38fc7b5858f1f0e3dc47dd8f9a97bf0104775458f9c7e3f1c5ef858f0c263d3688c8463205115e629581cb283e47f4884836927d62b84a05911f06ce041c3958579292a42522bcc3d50af23d34a86511f8a561c94395857b05220a4c30282fb2742192c1fa8314a213072c9f64fc7a0a64bcc8454fbb808215b47754fb7806a49d27b5cfa720be4bcc84b4f69a77654ac18a4e3fa44e152c2a690e6964b2c94231845922552c96892845b223d2ab65568f691ed6115c7b64aad955a118c22c8fc6955b3eec22d8fb68b1f2c949358bb087b3184c7d441cb8a460f6402785210cd6072c1b48d7d286e39c458a85530a3a1c74392870706ce147c28d80c3020e0f0c7248e3f254e182455692430912163a1ecc72b0e3a19ac1ec855503961ac4180830d06ce14ac879d0f307a93d2e01a83a1103e1e040c78f4aa1e7041ca4a9273066245dc46b8c93a1123e6486a90c710b30174a8b43d983960da40e990f307b216743959495268a092c12183f5090212521ecd0f30396074c2ce871d0e4a19ac3839495268a082c125824307b22164a8d43d98a3a0d84393871d0e4a19ac38384bd06ce14e436782d10c0e47bc1ec905920aa402c829905720c60fe42318c9324be339a1ecc3d900824c74a6480412052407c80a85b322114c760209119216a16d4884c2c528f143ce0e583c703a542568e9833311ad424e16290149e9702040058ba287b3439486d90e7214a0f6480d43f5809654aa0e5c52b0cd615642a781cb0a3a181c8f780f70e4a4ea41ea934524164a9c11e940b2a4e11d4a808aad096a43cc7a583f50817102c9314f4ba03e409480d931d2045102e22d846321bd072e2a785590a564af428e851b020e1c94a8d80f91e9a04849d483d5246a092c11e8f4b08161c1425c81caa01f235c8448f9925e641426bec0131af9072e28f8539092a5404223868f2212072c7b8904920a6403ca6341cb839601040198f9a839709a477587bb0a2615b4425908f202642540e59092a91f18b432d546f83420f8aa04cfa91ee20b147c84c29848630a28e9d0d521123e648e99050a6c7440c16290aaa68b52549d487330242229407b951aa21343dc871910f263a44225efcbdf24be2ed299ac19d02ba30a256cc33915b14bce02e91baa3a701748e9521f85b6543a8e9c547237700cc8e982689d8b234c01a8ec4875b00c41d64e6d807e118c93a4ae980be017484646498c922ba26b2c45b28dd2dd601e8f6895b7151c13447a78e060c522ecc545107514ae29592f3267114ae3d380952a0e1e9c91580950486523c29585d9023a525461447a781321e9a564d05905923fba24cc61309311e9eaad87a6955b482c9d4953a8f4f0da43d343d9858a0f623d3c71d1c6a2dd43d3870b0c0e180497981070e4a04749d480c327d647bc55685a1078e18143318707092a1a949a24aad9592163e25e87ad0c0e1c9424a846b09ba12ec23a83d50a2a0d846b2951d15b6497c40787ab155a163a6b2cfa120b243a48808b798066145a564cac905512dd699e87a696a7417c85882c522291e9e04c87a696a342941629052969b415416290a68f4f556c3d347ad8f5a2de259bc33d15e91e9e1b487a695931c9438e9504954b359456447a78f4e525408e871d1c6a4bcc392872b28162a943838305061e54b2552c4bd06c22d443d68b751cda2b6a42cc5ff0e5612541db95552a49) (ReplayFast.packedGroup 6 0x39f46cec47509da0f2465c845d1ab1158eabd8e930a3e14e427784e90ac6367401d92e3073e205440b87631042210ca528f530846184ca9e855b1c0e37dca4d8dfcaa7b3ce47838f1f2937129423a84469b3b3a4c29c8d9d08ae3c6e21d885110360e6a6cece932af6158ca9e851f0a3a14e427784eb1e36156c703949b1bfa36746fb94a5104a1d8c418881507c2000c1cf4d9d89da51a423a8d9d08c632e278dce932af6158ca9e84bd09de13b42749579294a3c6c23191af102e210c21186131e723c1c23a8cb8aaf3147429c84ef09d613a44128763108a20c440a8423073e184c00183e12af13c6e28f84ef09d23c6c21186131e723754a348f069e37147c28e853909de13ac42088431042205c597839f00060f8478d957d1e2251a4776557d8a3a526c77b956d87923542a9ec51f0a7213bc2748d710ab6365c30984231082210c3b188171ad752948d7839b08ae35aa2b1d57b0b0609842b1953d0c1646fa7a9c4ef09d655b278dcdbb293637126b5cd8d1ad651a46c244d789de13ac27484a51e36234c40a88171042210cab983e1084a108c7a980a5020e182c6ca80db09ae179aabdce890aaa393c6f252e388ae0e84971843aaaf33d246cb8f1f29363ce221dc4eb09da18b421d5577816a00aa6dac45d08c63bf46da9575834a0fd2a7cc10d29f102be05780b50f9955ce27784eb0b660f7aab8c0830f022122a52c4ef09da5292ab7c82b0f021e12ab6c0a507c155ae09a802aaad30cf496b4d398f8a34e2a9ec4ef09d254f20d8c7cf01520ad40d88760aacf18dc17954f9805e020a9d1d161274611ca69bd4f91a6e1f32904c249241119c61bc86810e6912663ac92fb0ce2473c8bc920b151612647a14853817e214aaafc67f0d61556e3ac85fb0a16082c20b555580262fbaaa3c015004603627e8cfd105294fc61aa93f0a7af06b49eb937aaa7f19143208734a0fb117422b907c81f73aac31480fb232154f621b9525084554ee2bb8292aa67089c1148a2ca2eb45d41a755318e6e1ae49bd91750dc554b62159525908a2062972c63b0c721cd26e4c2350e8654f41c141d1845203240e8463381e24b9224dc74904720e0c40588bb0ce61a8c40788790a06522c0b69525067a19cc3a4823909d20db420d860f02de0e0c40588070f4221744428883288e4d2c319849b0256017c6e45525867a1d2411c93a7283522d6405880f10ba21e4a2394db1a9e462c45a467b8cfa19ec29b41938e9208dc9d38192aa43169c9ba551f8ea64a5c33d865f0d614c2611a9308aa0b092c3ae91eaa6134c2408954c58bf652de3ac862682ab54fc0aa548b82da19cc3a1838310161e8442e88bb11064d2c22d869ea5e34bc4ab145958b2a522aa37c74528dd522e2ce91f2a8f30edca03546f846e10842815329867a459a044c5fb0e9a08f4994408781120004043467181ee19c2a36d45500564a4403582e685d3096c174545b846a0e12a00c4c5085e458a9f5c4ef06e617cca4582d6a79705ec0d45323846a2d3a087c2352646043a9d5c63d088d4e8686e90ff08be4082965d2cb21c2444c2319024a6bf117c86f41f58d7207d29aac51b296d4d1620f945aa66b13143289140a6334384883845920491f7e39287190c4107d615687470be21f7c16a81f503f650023efc7df0fba1fec403834f03e24c2a077c0ef1d154c0e2d281578ea6189a0a8c54d08b204aca36400582ae00140a852ed9fea46ce16190b0a36300c4a62512b84724c0a7eec4bf23612ab62a68aac87eb07a41fa45d98ba217627e1c7412a6128e61178a3898d71cfc6354f698d863f0a763c6852755236634293ca919f0cec8d947318be64d522bdc685274115e636192ec83ab1a2c0ea45738b023b1a0dbc16b036d126602184988a571c0418a449989b2037224bd0d5218e3f9c8288545092e4d7c1354497873e10dc01d8fdc8397072c467809706ce14ac3958499092e15cc46b8305065d15ce24b866b03960f3c048852b01be545224bc499039615cc1e9862307920f3c4678091012e0d9c29586cf0e560da42bc88d711b25104197833303aa0c0418182fb0412086493681d322564bdc3cf84968af31b3c86a90c721ae1514a8a8301061a42e480c862f235e118c3b54499839615cc1e983c9119e022c04b83670a56096c2bd858f0c02181c2bc866b0cc614dc1ca88d9093115e629581cb0116163c07b86070e4a1c743988d8f0ae60f4c31183c9079e233c048809706ce1b3c39583690af20c0418680df066220b428f820924da4bdc24c912b092f125c7b4512ba20a440434b93349ed3557ca3c91190d2e4d1224cc62321aa433486990c90932432a2bcc3690b1e180416d857b04b61b3c0e9912b11b23da42bc512ba1aa44ac97b946e8ae7072c1e7852b0ae617f493185f9119e45c404b83670e560da498c88d72a294c66a20832f06660bec94b93eb24d915ce0e585bd119e4c642b952959c9e431a467c3d32a9915ce29588cf0ae64b22467c71d119e092c94a48cf8a560d9c0e58097011645c41e788cf24da1b3c395951f11ae0cc419983030b1e181ca8292f52669547e0e5951b879e545686395079c9e4142467c1cb0e3a045c94a88cea8df431c86490512146433486584370b7602b41fc946e919f072c29583c90ba2024404b83670bda0da497b8e4925ea233aa82d2f52202)) (q (ReplayFast.packedGroup 6 0x110c65e879f0762117420b8dcb1a2e364410580f9242a4ebc6ac442589de13a465884eb199e279c4138475088a110c65e8425076211740258dca904f13a4411ccbd08ae1174799450d89da13a4663800127be000c74984ed091a123c643949b19962bc419e83af08c20ec41e68f44887713b427484ef091a33b21d8c46308c23b721d7c71503ee080c3868f2a84d71c540fb870d067a1a8c70a9562805b03e420b40019d2610a4001802d094a208c1e983cd0fee13bc27680011db2354477b8549006a017c70083b080033a4c001802d094a1fdc214882307a60f341358001104e214421d84571cc909ae767826b1a89000627784ed075e0ec4286800100be4b8c69f48238fee13bc2768f031e6e208c1e78ee30a92115c971843b000220ba411cf370fee3c0c27784ed07aa357c411805f087620be9c483b08fef0f0c1e483c71abe3b8c79b826b806a1524971402d805a13ac2768cc4805b09ac01643e1817a0fca1efc33b105a318a135c48307be0fa4749842900060f8413584a50882118c22b8dc51e6e20bc6c6839509d2279c3418841076e0f4c3fb484189d248541e98d50905f07a402584e501ae03e41db81cb082d11062748cbc88470044a7f426b9d2609ac749842900061294211882307c20e541f4844090474b0c1e68f3708b63742220c3b7000610a474984ef09d613b47718ed91d9e0f4c316845b1a7e36bc02f83b11056209c3c08851088204b474b825f0d0612040c0804b29f236023fbce410901108e252848308451a0e2ba86830a6d108e24484ef09d2339c00184291d2607dc101870d19fa122c1db8b071b06501c62c8c3715823d3c19d8277117e1e8c0cb84231eba14541e68e131b2a152c08691ba884713b476c8ecf08764e248eb43e1805a0f9c1efce9304d713bc2748cb109a612146558cb70ca232d2016c48309d613a4667400387c20f7c1358e93000600b427584ed08463b4c703884110961fdc76c862d0876110422d812d1b5e0c0c74b47f788ea1fda211c61325310f861e1826a87bf09ac1e18e93000600b476e8e9300061b74309853d09de13a444b426b9d26000c016842907c23b3c1ef851504d637da1f0c0030c2613bc27494a5104a211421143dfa8ca3d7428a83e080db013c05a80d6805b184c29e8e07253221044218763102e52948d7839b242e234c22e8457005a00ec6dd8d4b0736115c46983df2ada02d41ca839b08ba234c8d784750fee37f46e58d5904b204d4036802a8fef13ac27684a519890f7e22b8ef71b6a351204fc4eb09da33da044c09f03860352001c00307be0222212c79f0822105c05a810100550fd62e0853687bf10a428a93b128ca0f0c1ef83e19a3a36146b887f71ab90f7e1e1842928ca145427784e907be349c6fb810d294a1094422882487bf10a4a3284ef09d20f7ca528e891aba04343e1884708490f7e41587c51aba34ca044c003085214547ae94651c2e2b6c6cb810d1ac5000e749853d09d613b4732800307c200ec04492e3073e3c7c79c881507be1d8c7a494a5094a3c1c23a8cc487c339940018e930a7a0f8422b92e3087600d44268d63104652941e48f0687c3365c68c853d09ce3ce41ef8f4907c2118c6ea804b03d20fd40c581a5034606746b1951301ae041c76243e189d23674a4d43df8a7a12f422e8e0d0735022601d8b711ea5000e2148e9309de13b42748e6b1092000c2128423020e182c2f293ed0b5a14b42e083df01b602240648b5b275a2d7a1efc4eb09d213642bc8cce811314f427784eb1b160f7c4178821104620546b540038a7a13bc275884110861d8c4108817294a0e7c46991af073600b4001803b08ba115c1f08de50bca352c6dd92f7016a47bc04480d89b7736141e48d1c9a97362c78a8f111a9655d46dd4de58a5a17047888eed28d236ea424ce930a7a10a427784eb09d217a42f385ad0a5a170430584231082210c3b18821102e52941ef91af07363bb46dd845728d23c422b1c4ef09d613b42748cff076e33c22a9c483078110a62b185611d26154c7478de50a7239f47418d5d1cfa184c94c8849009e13bc27487bb0f861d8c42394a50852041c71e83c31dd938f605a8e3c9d073c6c741529989de13a4ab9842320fb210c4174f1b8c2613bc27486dd112f108c4218847112e22442ea85111b8d3a3e74785629dfb1d4c30f4e8f879e34ca744c3c31a8939f62ac8e8e96f3006c0b14adb89da0f3c1e18d6316f23c1a424c5590ac213bc27488491c2e184c21188410ec652941e18df6909315644248d97079e34740198adb0f761d8ca5283c31b0921262ac8e8f04d713bc2748613084621243e2826a8aa7158c2a98e889cd713b427492988ac7158c73247f78fee52926cec4831979158e74985392af6158c6ce8e6b007e39f422e839b102a3834425843a9cfb147c29c8f491b96381c42088430ec6205ca52839b1dfa115ca348f329cd7367429c92e3073e383640a88170ec6210ca528e071e923ce4783845d08ea526a703c4ef09d2184c2114d9d8ab614e46fe88150ec652946ce4dfd886e0e6c22e8e0c9b3b39ac29c855b1bfa367473e907d1e36381a73ec04125c639f26cec5390ab6147c27784e91b3a11d4469881f102e1f144218425020e54f4aaa9242aa7b35746b8549b89da32e26fec53909de13a401d92e3073e205c4218425021a) (q (ReplayFast.packedGroup 6 0x27c38e84ed09d207cc66383df08ea105c08081d308220fa41f38445000227a41fa851b08190f7e27481f30002027c38d871d0d5613b4663848b077f0efc24a41f383a6027c28293dd07d214243ae874f0eaa0fd439087190002120c2768ccb197207cc33f81b913b23abc9218dd703de004c07c80d883e713b424787f683a7027c0e9875d03e610a424184e683a7027c21481f309d613a42768cff0e3a1c6c1db848b03a62c4432483de83e710a434783f5013e1c74000864d0e2a13ac0fb82030e1a13b4274844119fe0edc20b80fd02021a7c0f988c10cda20441c18751193d110621484ed013e1d6427584831a021d7464e84410e9e1a3c1fa80010cda155c76444418002193438a81f70e1a184c23f4429813e10a427584ed09d233fc3aa8d028853120c04f800109d613a43558d0887eb027c38e871b0002193431f863d07ea10a43aa875d077e1c6c38a84eb03ee1c342768c9d1a06386c27684eb193a212419c934318bd10a627483f509d6027c38d871d000218f427683bf19fd0fd6214809f0e321c74000863d07ea12dc109841709da13a41db8cc68853027c38c871d000218f41fa89d9096e084c20b87550e9e1d741db871509da32e46668ccb16be321c3fb88410af6313a1fac4ed09d20fd46638505013d103e9b9838487eb027c000863d0e3a1c6c1dfc3b703a710a420b409f83a6027c22041d38906526c04fc09f081e209c26c867f013e0fd42078827000219341df8725108a142c9ef8207048e212c9f384b70c7a490c013879f0aba15440e9484b8e2a13ac0fb82030e1a13b44249485161d0efe41380010e060efa273c48f10910efe1df809f07ea103c413800109ce142c9ef82070416083412387cd082e4b941ca83b907860f1c0e988490d860f9c25b8537004e490a424c4eb09da327419e8b0e83a700042af81d2877f0efc41380010abe15442ae81d38aae074a1dfc827081e00041df870327bd0efe413840f013e000427584e709da212464e89cf139a134c36283bf07ce142c31c8537041615f420b48498e2a0fd438680010c9a1a7c460881103ee0e0a422c827081e027c27584ed09a63312420c33911a9209e207809f09d613b44138d351989209e04f867f081e123c04f84ed199a0004326871303fe07dc38684ed0ac62bc23fbcc87199a53f4578467f89da2d7a301c63b0c7a2762207c09f104d0fd604f8827013e13b42468cca877f1b0c2698735041a142a04fc09f077e120c27584e9091234221dfc09f09060edc24580010c9a1c5427581f704061c342748b11077e318c19d92d702963f3c1fa8b76877f360c324882c83e7284c50a864d0aba15441ea848b00f22c440f9833b18c62f7434580932859027e24183bf081e180c23b809e88ff0e0c70a869c813f103c1df8603013e10441f383950d0e19fc3458723043e139c00092e501f2084c27484b71e3a122c23f89e70a6d11fe000864d0e2a07dc101870d09d215742a8861f07aa4fdc03c8c510fee2bd204fc72308fe027a301c21f0432139c39a83b7090212b4208440f8e560efc10c840f09021114000863d072e040407e84830bfe180c00084e9081b279c29b802b0aba15441ea809317850efe000864d0e2a1c4c0fb82030e1a13a41df840d0906122c24483b70826105c1ca83e707d21cac4f38af519b2210431e85370aba15441ea807903e60cec5e18c51012622b2420cd832436314425e833b29861a7c0a588b916c622bc67286e319b520beaae8ca08fef0cec0f9456389a24f4c98944d7829655a2206d31509ae0004326871509d607dc101870d09d20e54241848b09120edc2068a131a122c4420b86490f3e15742a883d500f20f7c0f9450d8aa219b21dfc603077e105a26bc0010c9a1c5427581f704061c34274863d081b120c2458489076e2c44684927d1b06341c631833b25ae1a7c0a588c116ee2044ab183f586ca327a1d7c3950aae0fd2135c5a30c4d06f60de802a813f084c20684ba800708f489c400180063a4c27784eb09da13a4000809f0a1a0ebc67f8cf109ae11d420885fb1a0e122c2448b111a1219441358d0b06ce327a26bc001013e13bc27584e9075e33c42768cff0ac6110e20884130e5610a610c8480875f00040018e93075e10a43fb841108261c9410984ba88530ebc00084d708220ebc1cb809f085213a4413844313ce1e7a26bc50d00063a4c1e383c307923b8c6af854908ba135c7a2482789da13a466348238d8612ea1d7c50d013e3a4c27784ed09d233b41d78cf50ca2122467946c983824d421d7c09f0006000428684e909de15e45b684ed19da122c27684e909de33b4580814b091233cc1d7833d06ce3252286c09f000210a4a4d84ef09d613a46738a0719f228241db850d26c2110c3cf409f891a120c0018e9309d613b424786c91a06027c58786511a0a13645b9814b075e0cf41b38c9c8d93120c0008e9309da1b24362c74f0d891b266658ccd0ca232e2362c4d32a6e3da2286c4110f9a11d41df8213084a12ea257d44b0a15109636286c90a6d0ec62fd87cc80031434241800100063a4c27483b11e8a1094771845d19791096000800307623d142148e9309d232f495f846100a637421d8c3cd08520e5428684e900023a4c7328425104613bc2748cb109d6333c1f489e70a1a00041ca84291d26139c23a8445095e) (ReplayFast.packedGroup 6 0x48a26f2c39107263792787c675135d37661ca8397097637642594f07a31636ca781c393072a0e5c81e903f07f240ea77bc751258d391e1198e469cfb0e4c1ca8e7c90671d044194eed867a3c3a771c7511c693a5e74b88de9dbb17c42f789111b1a246276cd0a320a20b1486a4a13846e284a769d0a320a20b0c7f34ecf8e76516c8f194da9d9309d43194a0d89da13ac5064eaf923205b44fc49b187260e5c4d88d8313f13a5e50c8918938f1b244e34e9389822792747c79312213a263a4873d143d3a0e82894a3218d39f607c84189cd74e6ca2d4e658052007c01280171229392e35b873d0dc539060648e4a842f085c39a42eb85d609d418c89431a5b1a0419741a187f234040d08d2c9c7b3754243916a9c371b242714da18e76368270bc1cb260d384e14c82929c1b08c45a74e078be217bc4cc8d8d13ad37f6a5c80849bef15c4aa14813846e1d246fa850310ee17ac6fa823707260e442d383d500f2204c49c8df719e648dc4cd4df7a46e28126fac41d1272275a50cc393072a3922411c395072e208a49cc393072a362a24cc5fd093124ce4998a191271379604c83d49bab134c45947938f2603fc48bc029003e009400b89169ba3174c79249cb86ca272a6e5c3671395283e1c9839702d605b44db8d83141d37166c189ae89f71d0427d47938f2623d26ddc8df11c24ad447d4db5899a12fc4708d8511fd1e4e4e583650f26272a50cca19143d280e20e842114051e3e064878e9433130c50c48b3872a0e5c4594daf8bde3c923c9c94d0f2636bc290852f06ce17a26d7c9ed0eb64e023c9c79306ce27ca3c9cd8d12f2275c49680e9083e17bc3c94933926613242678a14926724d426089329b3b367426884cf1411367649884cb1269365e26a8d849b2b08dc0898d918bd621dca374d8d8c0e0e4c1ca8103083136061568d809b1717ec2084d8583724f9a6c0d39926b63f2a6b8c2f7108135ae3408331041247b22c8c51b0a4e16449454d498d6e352439b865110ca509a6b1c645088d357e0b687a110ba220c22a846e9a6b34d45e14d59a2ee4f926a8c4d116c5352e39a84ad1a6d35162ab8d169a7f54942134d37aa7e113269acb2111522f22699c74d2719172e378938c8337066c0f74355899e08b499342c18b960d5416045bd8b7a16fc39a4d2782d60ceca0d4d1d89962f2268cd51326fd33ce2fe8cf29a2f181429b85c32321192e38c864a9a1706d411e8223023e03448c04d098b7a170c9834d0797162e1458d88a9171d2ab69f285c50c520b8a3bbc63d08990fae07e83ea8ccb1ddc55690750a7641ca32fc65f0cca14da682c20b2321340e5e18ab7178e2eec5cc8f3517890e6e1cd856d106d340601d839e99ff1d4c0fb4ced8b8633b267dc03f073d33e631782f499ef00ec67ac53f0ada37a2679c74d0c4d33c654580dc875f18f41d74cef8e361cac3134ced838e0aec05b82e687d70fac3e64b03883a2c0a675c5fb2a4d339e07b82e699c703e41d84ccd8b861c9a41ec7530b464ae2203c67302da107c2f780e9080e20f42384ba182f62e82662c62f05e5328634592648ad315a45974649894a192264fc3b70059327688c8ff9058e42d264ac6cb06ad318e2af80de98bf0a4c91e806f2321313ea5d87c284fb0ae407e8d3684f71f9c129862f025221fc3b0827b04f92f7627a939096ef190c17f4b738aae17925b8c55b05512dae316812b28f92d1e6238b1896230114ab54b0f86e205ac3d94a9399f6339c20f8a9295ff2bd457ecafd15d914060749344894714049cf84a295b74c440d694028fb71d6c71a42cd859a1f6c30a4ac18bda0b52552c2b9016e542a54ac5f10e8a51bc2108fbc94271d14a3784212715281e2538446922f272c4e4802a922b245c48a802a832b065411893a6825b04b4ab349e78b820fca2cfc2312915165e2cb859f0a6d273e7ac8222939b14c429185e88eab1d5455248d584ba42cc4ba48b58a8a14fc2a49164912f14fc7e348518a4a14742d5484d97fe305c425c33d15950ba612e82e890930dec3ac85fd0e6921161bc817f1e7621063408330904f0be419647f78e8605b48d0939c8eab0df45a34715846208d45184713901622ec42e87a1067a08e421d8741288e05b49ce84e1283614f402f88b48e1b2d7466184cf19790bce2b683190b1a222c3e387e704fe002c179467f80a2480a274c25501461d82273c25320fd135e40c889929a512169e288d288ff012c6fa4441899e08b496e443ba8de478cab14429897e2a549cf890e881b131448743f5898e4f3a101c20923d507fe433885a83ef49c431341f384924ed204fc22d25fd00062778001013e13ac0f984ed090633aa000c40d085207cc04f800103ee090426c8d350372180c38c84b90cda14748f7831103dd07de206842903e64f7c04f80010c9a1c5427781f704061c340ff874f0a16091c5ad8aed1956320c26b8cb483ff07cc04f80010c9a1c4c27781ff03ee1c3427683f4885307cc04f8485087510360f9809f0002193438984ef03fe07dc38684ed09aa134c1fac483091e33bc5b58ce30ac62bfa0dfc4d3232d06f60df81bc87bf010cabb41f3813e13bc2748cb083a74f64371409f8002027c35581f303a60fd438e871b0c9a07dc27684e9198e27a466c83df08ea10441f3840d0cda1d44645848b1f9e31447918bc2881b)))) (q (q (ReplayFast.packedGroup 6 0x4cb2419c1f114321ec424689a28f631cf40fd8397072a1b2407889fb136227dc262842f25c2554443646b383e200944d3890901e235c417b8a05042234b473e85638e4a487c1ab44ab872e0e543648e9324bd121e340833288031cec96041d181ce1ec40e841f183e220cc49641f183e226f401484010316005c0e18163095608cc4f88741090e0e441c98395072e1b244ee84dd029613348219035092a115c6c18aaf135d12ae24389e8888700d46fe4401890e10040f88029003e009400b8395072e26f44f486b3122a1b2478d848b0886158c47a8833125a137406b9007019212aa2b1c563106707c44de83630801158e00f80170052009448a8097020e27c424589e10ce6110c24389e90d663c6c3a08397072a07c44de86c907220e4c49684dd1066452c89e8fc510ea017c8cc88bb0a9214fc34d44878906100426c8443090e275c247892d13ba00a400f8025002e24540b1814b1e05121e20086b309b224b40d7844313c2375450689f10052007c012801707260e546c68e490826266447a80e106e608a4247891502da3842221c56313b910064f9840113ba13143594401923214cc290866d090e27744f886511e5a22cc221893108021cdc2778393072e1b8c4638dc5110924c61c9914892331adc359482386b2245a359c1f1072a0e5c4de86c913c9110e1c98395072e1acc22189d68d6727744f88d4913ba121c29985210cda0e5c8ad8563982245aa243c9dd090e2b044f88d49090e272c29985210cda158c41183970d66458a411c1f1072a0e5c4998d9d138d1ace4e585330a4219b422886b28ac714cc290866d00520e4400b8397104624642288563228124660148017072e458c22f85632089208e0148017072e117422b84630ac6410a243c9cb126214cc290866d07260e541cb84871b2e208c120850b0e3a10444eb83f9229a11448a7482393d2121c4f98d971b0a24c429985210cda27c41c98395072e132c8a7916307f2208c49c8e490886531c21088f49047208c21789fa890f30442434823940a27fc4d889f91046122c48c44879262000429985210cda27c41c98395072e27cc26d89e50e6e194435b89ed085e27846c18443090e26bc4eb8e6506e219d419d83fb1bb927b600089f107260e541cb914d1e7a0fe44eb89390886123c4f689e11cca3c7c430934a939707c41ca8397139627c46a485330a4219b41c88393072a0e5c898913f13ca10bc4eb844313c12b060f88395072e386c4de49318a66148433689f107220e544988d49226924c60f88395072e272c29985210cda0e5c1ca8d9722aa24c44f2842f158124c629985210cda0e546cb839722aa114426d8930904719d44114d9793e2352632889f2982307c41ca839713971b244de493187220e541cb913322a6115c8ab48b3872a4542434c67506721a7a432c3610cd91ace1c883972226441c22b90e08ac7123c0b144ab83e20d844b94247839618920f8c9f10d661cdc35c85330a42091c336836f07260e5c0f884ab1b2e27744f2865109d613142b18d8313c219cca00840d10d2219440285051176231c78f88890d361b7c4f685ed0b06174430f456393ba1acc0f884ab13e2365c4f289af0cea07fc4f08487098a1cdc732833b256622e44579396895712ac49641f1916612ac4f886b3126a24c43288d9d0e6e1ae42b195490dc607c48ba4563895627c435989351262158c3c98927055a2492459c9f10d6627744f485631395208e19d94888ac71ae411c954883ff3c440ff840c8957070c2998521048e19b44f880290722005c1cb85630956138c35986b913ca277441193351a92058c24389e08d67091c4f944ab848e12ac35c89f28ac727cc26889dc89571acc0e18025002e0e541cb88b309561c8c25d856301ba3042459c395072e1c6428284b289571acc123836f13e20e4c1ca839709564f9c25d84bd0e4a158c73e89f313ba275c39b865109de54c437182ab115e4c1c4cc85f31b96226c6c18f0e8ac706b412389f10052007c012801713e6277447a87370ca208a42b1848f122912ae1c983970422120410a84f3116612f425587350bda372e12389f113e627744f087370ca213b6276942a9167081c28586b3848e37643598247104727c44f489dd045a55244f94247848e0e5c6728025002e037445982471822208a459ce07072e091c67288e11baa24d411b89f10e8222cc25e92c110fa20446e547658eca02126e5c7411b95381e1238dd513e227744f488f50e822e5c43e88111b970d9ca2d89169b1319cca12890e9583120c4f047ff867a0fd61189562848f27946e5874f09b20fd49ef850b122e091c4f887430052007c012801713ba24b4a7a891487eb372c4f281b30d7a1d3c4f884bd07ea27b449c89d71b122664078870512f20ab41a787ff0fc22b043124d8989b224b43c984990e8623d4720897887eb27746e584d9125a372c4f289f11e2a1e4c39f84bd03661af4275836f0052007c012801707260e541cb8e0713323c7c402890f07ea278471e8d83088624544d789d7044e362278fc73f07260e5c70388891b8b19cc33a8dc513c13c5625e8dcb13ca1af4014801f004a005c988880f0f56201494183f5029638f448a4dcb93ca27a46e58f1b13e20e4c1cb89dd1fba27846c18f15135d3c6e25f89dc9e2b0ce40b748958b0a161c44a4f11885e) (ReplayFast.packedGroup 6 0x506c3d0887525820d946ce8dbb14320d9c5024395804a1acc119801f044a14cc8b3843b0836202c25191d5080500a611892f1110500960f880250852123448d402583e2124c00f8edd004a3a5c20d8533122e0d941b3890b124208b46e84025803e041c11b8a130f623a3a00bc1f1091a124c00b85291235005e0f8848d09460e5448b8579003e089400b890311fa23ec3a2836502da4ad4470401789460e5448b8793003e089400b87451426267c4ce836502da4ad4493401783e2124c2468395122e15e41128029004a005c504836501aa1dd449a4529872a1e4c2bc801f11be284c48843958af207c42468493072a14a4299891a872b07c42d4848d0af208c41ca87b1803e08940b7843b102515e60838099044a0e4c8648391218e0e5c86781f10d1e3e6401a805f01061e0440f889328d6434c35690d708ae158e2a483a08a5f007c11281f10e8a39e49b4816502da121c4d94529803e237c210891a880727e450c88fc803f07c44a685a9091a007c1caca09044a07c4347839107260e5c86990c72192433c6de845908ae414480c831321ad007e0f8894d092616a4251852f003e14a41ca84030ac50e562978225072a26e45088a0b123e05d43d889170e9205bc95a84cb097e24dc5108579142d1ec648f8a0b03e208940148025002e1d5c71a8365120e262c06a89370eeb058c0a580c91fa9100e3d881f10b5208941c8839302de12f41ea807908061dd22b1c793052a0a84981830f239514ce1128e3a8a5f253429784290a66158c3d8c7b103e1158e0f88563104612344814823844a05bc409c4bd0eeb36d447d456383e216941c883930ac60f52359c1f1091a27a22b1c235044a07c403c848d0806246c50792a2880724e411a82250e92204c201816f099627da299c52f085207c41c983971b06089448f8a11046205b42998079032e1e84246880b22ce2872299c391072614cc1ea452f83e2245c3ab87930a5e4a3c10184868a5f07c448b85330a5e35aa299c5a903e114be48b81f10a5e1d5c34086b106120aa2297c1f1122e1d5c34083d30d620c146b545218d0211ba112c22503e200a400f8025002e124c48a4429892607c2112c22503e216a44a64225844a0e441c983d4844b08940f89431122e123404c842912b61a041e981f108de254c9588966894712240f8446f8e96552a214c337128510662d482a6880703a420e92d929b50bae82c8dbd21b90896201818b004a14bc15f82eb24a608943c993c9066e26ba112c1f105d6100c0128419122e1d5c8f58387044a082c11f886f00f2009429782bf031607c4014801707260e542448163082610a4251846f133a23ec4df80c909570ab47f144a3924e24a4470892f055a42ac20e893488df0e4c1ca814b203a407c7e9902107f2032447c44298a661484297852911d225fc4c2897d124a25ec0b6841d032110660f8818b05d6494c2d48403004a14bc15f85330a4214a419b8419054245b424684a308de25cca5a898512fa10a49448981124a361425e925e88df062c929846f133a0ab44df446f846212ac477846f138512ae11882ad11d6268c237c46f261d128e0f8868f07220e4c85390a5209a36f4858446f87260e541cb842108de280c4d289c50826104489582130e4a12ec50b446fa562204a20cc23103e2062c92985a9004a14bc15f8bb7091a128c23788ed132a26a44db8a13083237d44dc446f83e20e441c98395072e1a042438d2d08de0864184830708261ac420589f70ea62a4c20e88fa894707c41c8839712da25f46968309060e102a175c1f107220e4c17585a907a911be11880250a5e0afc237841911dd11be012852f057e08bc20c930f1385106620c930f141110661c88397261e268c15690ad214a115c18790b485d707c424684890806009429782bf072e2514471893d12ae254c4ad82eb1b1a1e4c4a7928908523b3c491895919ca259a175c94503e20e441cb928f127e0ab484290ad214a0bac22b8459214242d418590148807208c19b89af03e2208c201841908de12340f88397072a1b2425188ff0b523792251c1f106c235c40b28397072a1b241c98d83141a08c425183611d1208c425592c1098227ca255c87d10224fe2237c1f11ae205941b0839706da0e54364895912ce1cf423784ab12b510660f88403104610646b882f706c20594696828112ce158c246895a8ac71cf41cb83950d9225641b684aba34a0d7c49144198832100c41181f105ee34b413a8d7102ca0d84118836d072e0e54364846f1d1212aca6d88710fba18cc4d091a506be249a255c1f106c235c40b28397072a1b241c98d83141a2854251ca1f09460d7c49a446f891a07c220cc403104607c40128393072a35c417b8211043234b42378563083111be0f88d7102ca0d841cb83950d920e4c6c18a0d046227ec502846f09470db40d78be888df0d7c497440390460cdc4d78823066e08c42558d8d03e20bdc1b08d2d0502253c4b3873d107a0e4c1cb8d8303e20bdc696828112ae0e54364895906c2259c4b085ef0d6e08040fd81f1091a256c4a984c10836128c21784030eea11ba255c9af0d660d8425546b381c207c4012852f07260e5407380e9133635c417b88b2895726bc25586b28f6316946f244ab935e03840f880250a5e0e4c1ca84ab106623ac6b882f70f6222ce10884190e4a)) (q (ReplayFast.packedGroup 6 0x83c10e81a902e613c427a86db092a1a3c91c88910efe207404288dd031e116476149a58a923c024d1cd4124ea359a4d0c2c9294526768e8899c933f1a3c9de83a0933b00cc02e8084933704a40a94999a35e20543f381290c5e377c2a491af270e206c19d8f18825b0c6409649978aee384a242c10d0909262e316862f131638224cac62f01a9262e8d48dea930b016c3b24981807a3baa4bfc21d041e1ab492683d3035125f6315862d0c5e4924754497b866e31424b9c7010bd125364a6836912e525e60a18062898332242608c9092eb2f242608bc092e713c4279896d897e333c66d84c519790bce31b82f2897f25b426584bf19a925b666184c11975259e0b68e468993554c5aa44c38986336c66784c916c5130e2618b6909822d82261c4c3099e33524a6c4f3129a25864b084cd18f925865b084bf16b9256e296851f0bc9256638085e692af15642f246db80ba017c36d4953801e533a4a7c62d0c5e3b6c8d48e98929b13c45b184f129be32f24a2c4d32899244e8da828111b209b413788270c0a244a4a1c679245124fe95b935d052124f633486610a6d23ce3ed88d690df3c1ca3944ab831e2daa1d1c54d0082115c6fd40d58a92117436e876b0745008e2f894e6802b23cc4378369125625d443783611376032443783690046005406a802704ba12aa49cc2d50e224dc2437c9cd2a8e21ba49bc5fb269924d63c1947a91c305ac4704933846e0442498c75304d524be43c946e925b0ab463f942e925319440a58f6c924f032499f45cd836a07ba05fc0bf0b9a0af2492c1010055248e11b95489243108411b92da923f01046c98d6892373b841d948558fca2302233c6a108ce215445c4017802e33fa48cc0171a2d245e00b8d0a922b005c6a2465f802e197a2c8c0170b21244e00b93e89223005c5884597802e165a1efc01707bd109600b84248d07005c34141bd802e06f20fbc01703ed242e00b946c836b005c0da4595802e1652484c0172a3d19ee00b867a920f005c7e64905802e3102456c0171159240e00b94e28f3f005c3cf48c9802e2322480c017286d23fe00b942c91fb005c8f04605802e181247dc017252d23e600b927091ef005c8d348f5802e483a478c01723e523be00b918091db005c8bf4181802e0602015c017005514de00b853691d705b47a0452f8ea614ba474c25f04b634b2472c25f04b649ba471c5452331238611892a291bf210c21348d591ae3b4a459c03b1fbd085e3928626842b085410b4775845a1dd244bc22d1b41220e11a8382834315140d0486f84b2235221dc23908751b9e72986e68c8b1914503486d8a9a225a424c75b239d20f62a08d868e2b08e438a483389e22122413c17f104d20c605993f087d717fc1f54823800239da409c01705a2009c94847b186e23a8a3c9c22d24191dd639d93568323089c0c841b784ae06da374c37d15451b9e2e391b68d670cf475946078c7a375a03bc10100ed01c697380708adf4d8c82c44ef9ef2202a1a6c3d31f210d1e07c87cc868b097c12d816b02da2504650895482070d34081834e863b20c46df41b38e76140a081c2b10add009e4cb8027063a1c2c0d98103083a181c482431d804e265c18e825b04ba1c2ca2a91dd05c217b438e8905041647ac12c825d11e208e447290ab20b20b1430b431d863a041c4cb825b04ba47741a2894704b2148c011853104ba00541b2836701aa24ec2f190b2868b265c18e94550e564fcc12e825b05c2082c38e834523d626aa1a2c997004e0c741a2825b04b20a7c6aa809b00f2244ca0b85a913a50d16a2a825d04b60b8418fc20b28190c760138237261d040e081825b04ba47745004027804e265c08189fd0c0e286c2f784ef04be096c12e870b28aa0b8448081b30e561c7439280e10426082c9f98357136a270418e91eb13a10c761b8825f04b609743a38235217e42ac8488345068e0c7418f92c48c0f096c12e91dc8af31cf4a2d42e981d24c220d9c027132e040c17481b312010ba601389970206108420f89fc8367106c47b41038206181c1744027932e097c013801d0046096c12e80150e1651549f291dd05c21cac2f6872501c2084c9f983570af21accaa0848f091a27544dd88f313d626b44f1891513de13bc1b786bd036608bc39f8ea28d67096c0118aac8af3265c12d8023155a265ca2a825b04ba0b84105871d0a16265c385945504b64f9412e82e101c21cac9f982130e4a12f42bc41ff8cf207fa2bcc25f04ba0d5c4ea892b137623cc4d684ef035a08a42bc848313bd15e612f825d06ae26ec1b789db0a6a009c235817524861ecc25d886d121e278a299c5d1216514be2d1925084070cbc196871b040514a637487090dcd139e15685f125de1852251cb7d19b110a62a48035063237dca4f87ca880715dc14d924a872f005c3a985a325150e5635386ab0e690e4e2a6853f20bd0e462108a58829f00fc0a7437f8e7a3e541c042258ae2139a0f8c22d045608a453a402590520dfa00fc35f057d005e4bc801f044a005c01286b30e8a128c0f8891712ae254c1b2816d256a248a0f8c1f109460e5403c80250d6608cc0c5801f044a0e441c983970a66459c3d8841b101628641ea87a113ee3abc3568b2511050e5600b83950f264a3c48b80250d6608cc00f874509f2062c11284a30a5e106c210840302da) (q (ReplayFast.packedGroup 6 0xcec573494f841608644a781a8803f180400f4a0d841a087c0904a0b816e0412504c7210e661882503c5e90d7e14da33dc67b0d6128160ce81a303a5280e34b853d198928061ea84750929225e0d6889693ff0d846764647a396191a4fecc4906762baa4fdc55b25d50c9e13a826309e20c9c2de853693f31a2c0c3862b11fd27de14981b511de074a4f9c5451a7e234a4f8c7230e321ac24f6c04f0bfa2a2c06c8e2701b927a623a929293cb2a1c53e86511511278e0c481d293c308ec8c348df902e0fe446f49df8ad6274a4eed40725e9275e33d83da93ab1bd42c549d38a7e37a241bc53f106e34024e8c4890781047e124811e939f01742b68efa9397067c0d381d2938f0f9414a49c58c560362099c1330055270e831916f2231270652b8a530672297a4dfcac9220526f638d872b0c4926e609b8188936f311c56e8b46936b325c19b8c5693672d3487749afa0ba42bc16291109347152c6c34783a8424352274c5c325a5033606684e90f0512c67f79059058642aa10ac4b10429267e21284b8933b0cdc19e8c5489eb13d4a05498b84de17a20bfc17f028125fe105935892fb1d4c2d292a892f33a848f19328929f05640af8812929b156448c417389a205ca48bc54d1edd23f6039806f03a523d620d8a30890b00d424248dd8a7a460a46dc04718c522ae2a492ae908b118c43592250ac511062208845208a1174819484588a2114c81c4441aaca411a1cac6b90881018e03183948edf018c68c419b80c6066a2dec0630b791cd60318d4a8e5b018c69b471f80c6245a369c063139d1a46031918e8ce3018c552465d80c62dda32bc0631089190e0318b3c8c57018ca8945b780c654fa2c5c06325c914460318fd089ef018c33844f580c622aa279c063151d13c6031864289bf018c47e449b80c6505221fc06325990b7e03182de87df018c46d43e580c6491a1f1c0631b1d0f6e03188f48447018c8d5412f80c604ba110c0630e69074e031822282e71cdc9c7411b835a1ae40e9410b87f2017cab8842681df14f436940cf8a220f8a031c221019e042c03140cf8442046c07789b91ada0f94085868f1d16033c0b98bdf1ae50d068e0849e8537184c8dc4221823600fc110810b27aa3a2a110c10b0682205c3b388150fce0a6c08d8e8b02e614fc2c58de701de088414b8e951cc20f6c7c183091cfe04b472d422189ee13c4884822087470cf424d43418216205c3b3811b1d1605cc91c86971cc10a6e727811a8443046c14d868f06823c9c7c18f9323523cbc1108dc086830a6c34780ef07a63a2c0b983c91de6046c6de92391c062244067881d08b235d214dc11b01de0f4c745853f09e213d41f28dc11caa26d2107c06b05364c920e4ccb5150e107466c411b9cce0f3c077410b87a603be077810b1a82393c08d410b821603bc4a68e85283a493468f83cd12f24962085c94d1d0a042c0e4820e82171a3c077871f0e5a359c35883cd1a82042c7c991a91a4608864be8e6c821703bc6b38d5311ba18b44d140ef8216253474284f109e6137407783cd03d61a42077c10b023600cc0778d690f861dfc110834103163bd44d743418e3e13c439684f7249a1ac42d485a325ea3cba110c11b1ad21f0444e94a90a9a13cc278894d1d0a136c367810b0e3e1cb427b821d08c608840c5924d0d1e1ac42d485a30cae4bd431592491e4d08866b487c30efe1534019899d1dea16dc7c9876f1b6d03be27984f1129a3a1426d86cf021603bc08d803309ea3ba44a7854b04d21f0c3e0877f113a195c3478697092a3a2c0c583c71dea3b4210ec62d0745083e107821d0352046c4bf924d1d16369c34781731301046e32e8d2901de25347428221043a083c27b834107de050c0c781a9087e0f0ca0e8b091bf235cc08d8dff238e380a21fc68f1be626dc74586ad1c3a262c73643ef86821a3c32e8d291b3e26cc4de8e8b0d5a0f3470e8df31316115c7db43418cba34a44a68e85043a13c4279899f1d160f1c6fc805f0682367c4d9924d079a062c6f98e03087e38741f785451c321bfc53584de87df26ec1f7443f806a253474284f109e6115c2a485631376206c6b9889d03d210fca47499f843a13c427a820f133e26f632e85830286018c1f7c3ef1ae526ee086919893732534a0e8e8487df25341f78e84936f37cc29f8fbb1c123e0c8d48e1d134a37aa4dacfbb1e4e3e0c8d48f2f134a3a924d1c65d1a52350402089a2936738247c98d9e935f28fc774854d13391b6e0198eea81df03bc0a18d3d0cba37bc4d78eb90db625fc76689b188c652a236dc1431d161b6c34849af929a3a141e683c3283a3a2c75d8ebf1afe26b6086926a81df19746f78d3d006613c427a8dad135a12540c589b11d7226bc76680ef078e3aec77a877b0f7a35a24cec033288503be74580ef133a35724d8c94d1d0a0f34a0e80631afd26be7c98ec308ae52a24d6cdad1f263b0c019868f135a1ab41e68ecd1d7218b47b549ad80663a2c0b98eea935710745d749a98a9253524d3c62f0632377c8c98dcc8cbb087427884f5041e1974688899f8352125232ec30d0cb923766b38d5308ae350232ec10b0e5a1c7c35884f1079a253474284f309b6042c34786cf1cce3a5432e8da6821725340858e848db7083c10e81a902e63e0c27884f5007e14fc36d8d5308b2267c24a46db807e) (ReplayFast.packedGroup 6 0x5fe2d180a902fe187471a417f815253640c4817f012e2834a4a92a701ea090c31589cd189105fe054861b0c3a153c2c18d051a4605fc50682210cde1aca0bfd4d907ba03440c480a9139a034c11e8d050a9e17a417e802b271a076c5a3893f0b823d0c0f380c3022a0f441e5849b17be0be40bf43dd815253640c483d327520dac2a78d05020e348c2f4938d1e860d5c684893f05ee0c144798f9920a2422459490d683130d9c1b494d913e64bec0548705289e1b2c37885dd0e02030c30d861d0a9e3414570940b06c24c940c49495141a13cc11088f111f61a0c32084b7295a338c1e08bdf048630d4027804b2596321465e8cbb07ba44ac6394bdf9a0a23cc5bed0a3219a422486585bb21910626a6c89f301521b2c5708d7d28164bec6828117022a4cc437885dd0c3618742a78c290b2623ec2788e5f031127ce0548d05199a4ffc1b18b7d250e502ca9d48d586662352471cfe920a60b0c85240a98152188a213c1e7084d237e2a092f2918b0dac17b8356908701044e946b5a656412233bd52d1a0112ae0208cf4893b34042b5849c887315040198f5a884f0c0c5ef43ff80be238a1fec51b0a4e19b21a6c03109550d0669f921681530f1c054420f87f2109c83e8dbe815302a48778d0f079a02a468294d923fe4184881860b020e439421b88171086109c1fc90f90682083c31492fa841f02a468294d923fe41842a68107041e4c947d480571c550d060549103020e182c68294d923fe418421b88171086109c1fc90f9103e1e040209287213202fc0328083069902a605485931a0a53641a092fb127d0d0605483d329b202cc90f88c50b2634140858341001e4c94620953a868302a41e98d0529b2164ca14810b9c4e24fa054c3cd11be3414a6c91ff0682042c6a4860b020e41345a890491bc216d42a2803513e6234c02e8815102e20648cc8843113210ac2ea873b04660f1c3b18b510712095400089b30ae20ffc1fe91d710fe05b433b86b5258a221c054885d0ec210e423848df82160d36a6c8d0523fe0f4ca04434182163414a6c91ff020e351408582c50699042e0858d4929b20f4c1a083c7250e02fc68291ff0c16041c82990551a82415a1a0cd051a49042e6a48341078e4a1c05f860b020e00cc46f885921b2042c86d48dfa11642346a0908e868335241e983c7250e02fc305810711be3e6c7cf8f9d00820d0490b48df9f163e347c7804111be485a6a4cd0529b247fc2b794d91a0a47fc94394750b7216b46a481071f42424402e951721b93526059825d0186010c08b81150796022c82c90dd212243a40158251086e151c1c4857106a2126c40a887f217e18dc87e4d25a3fe3dc22ddc5bb015a0fe4692849e9a8b0b14842885916a113c61bc85370d1213c4a4c4225871608926a0c3f913e51ace5d68ab70d662f1a69ecbe32aa62ee269bcd791d1a0b246f14d358a3652fa696c30129312d465a890e48d1b15d43464c49848631248374d29a21e434434b911296ef0a2447849c7a902271a478c5dd0bbe23c45bb4d238de216fc2f44d05a676341497d80992a06096402685a71ce22834a4a862309ea156ca778bdd13164e342968ce50e3607da123c74d048d347e3a685df03ed271e71c94051af1172e13a8263052a172c4e34d19a14a3fa416390e49a2f387c0434d118a7e14ec872490384b209b44814d0ba14643541638fe69a0b4cec99c93ff0132170c2d382a919e6262a67fc03f2015339691882a899ab151c7a54a939aee29ecab08ae294f72a4c53d4a4586762912662c689066132a634493429947153c2f44ca19c624ecc06d40bb8176393264bc3d312fd0cd6344833498ff032444b4c7d88c64e1a636c23f1a8d3196106821b0351315662a829e98c734d45d645e38a9e178a17ec08b05f931068e794950e361d3462046cb9dde4ea22ecc5490a9a176484146c786ae1b1c3654c5792fe4a9a62ac5770a2131260af8902988f16f42f24151831e0542622c1e72a0131061988c3d85ee0daa488c2db053d126e48885d7093530e634588ac986f1b1c1ab435386a619c22f1c5bd0bc52d1694d86b10d020a521cac697067631946368b45072a30f2366c6cd1da918863a68620986b18ac06e4c1186f2084410c926d0e3e4ffc5ef4a19803228625f4c5b724852f7e1ab836a97bb1d340e58626842f1c6410b4b3ba3fa146ca4c43dd986e2cec61c83dd18691bf637986fc974b52c41058ba4978346742234ba5a6ca14942884b7d8bfa0b44013837b0bba1d342ef86f116ef1a241104b6b80de0a4a49ec93d23952d860e5836a969b02cca6b44f78e9613da5a3c2d1004e0dec07b823d250e074c47e829311de034c93649ab9356291a59ec33717492c9611083e50d120a4a588c45f08812c26220846322812bae0a0802a8d0f2f7434385369007200c4a149fd93fa32a256ec41d1905283e6228a0f19452b26154826f1e852b0632f91ca8d971b2c29b4aaf83760d5c3668446955b1d2caaf4aa58b6e2a8e24d92428dfb1bf41104a93933a53b2547ca8f1526117c230912495274484231912c951f40c4816845d205d28fe68291ea8d131a243428536944306f425c418983a62f740c4419b8476066a50fc68d044128761e782a8943733b41714a19804206221a9c35303a5285e37886fb0441285622785e6942316e428e91fc941f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c465d4cc596ca2d6c20d8b62997730a4a8d46e5844e052c26886e4988f155c37a8c4698d306242f34c63a1ba42fc88288452041316687194a320bd31266428cc115de1a0c65c4c1189ca4b2a5f9c33d15710b96a30806b28be03dc1724bdf8026493a2c0c5730b0201c25eec1cb142d23ae6428cbd197223ac577429b8a760a6a1a6c45b06992f6619e8f08829f11640a749198e1624625d2c2d91749211601f884490d31d0c43447f7867a1fda47bc70b11ed2e76116921c972f05ec53549458e9e25125c6c741172d1c2e3858014970b024c0478099002a00aa5c0c5df0bba025400a8536842309d410841d18452074259ec2291cd506c612a81b091ff510447f4a99a032431c8288f1321ad062604a8b111c4a0622255ce4f11c50f2e48a84b0866729cc56e8c8a83130f3c1e98cef223e025403c801507960dd43ad838723d64dd42de82090bf617e4255833303122b0400b4915a4ae2f0a1e5c3d3012a0054305891509560f2c49e8c28922b447c1e986270e9a4e342ed8753012a45c458880150c1630a45c38ed307964fec0e382d906a2499c48a8314930315b44c0418994922a640c44b29991e32443288c84962f3f0c670873b19b12c46008927a9613414c87282c91fd12ac6805902905923f4a507c043299e0272504ccbd1956107453e439d807e36a41ce497b9fce433486390c921aa0684865494da0aa415c82490590b76413249fcc91099e2d52477c331288223ba454ccc504b60cb244bc455162244fa3edcbb317c20cf455e44bba02212ea28cc519141d197e58b833718d1191e4bd8af48b4b0cdc62c459197b22e745d8413b8276074a265c7530d61126659e8ac2887b2bd46458cdb16c6533465e428f84662b8a145c0f11651091e8a08b0924fe1102054c4f90e1a132c2668b68812b225c0548bdf012a355415380a904864a9ca4a843d01e63122054c4990b4e02a41478b8112761264123828a851f02a4558828f171a1f6c5c282310932160c532449997ba0a2a147c5a3051e0a2a201c5a51aaa19f46aa874d141251242c8864707de197a147c74d0c46189c38091ca85170a3c94387db0152304414587550502474a145c28f250e02a41458281170d0a2e147828b250e100c14784990fb602a42d38e271a0d0a2e147928701ee1264385837b0fb602a43118d090bb64e342f4894d11520a041458bf31a0d22a6311855b051e4a1c45483d50132492a454c3c9055245da147c28f112f02a42d38b8685ef5254763428f851e188c6778c6304ea098c12d8c110fb602a449f809905120a1ca4a82a9023a33942ad80c305f20bec17b80d311f252dc4548897293a305a44bc897159924fe3118c63197604749c6893e9977188c631938d265d0a3e631862304ea098c1478099292a04749d4938d09ea0a52147d38d051d318ea2b8bde9883176c0fb40178bb6005a608c0a90b461d4c313893d1aaa24ea5bbc74d04ea098c12d8b768d0f1a1c110443d84ea098c035843c97e7389c048871e8c4b0de43a688f10c49091e1bc81cb0e9a164c478824696630be448048a98c4617440548c1311523024598877517e52f7e0548b86851b0a3c69a828c96c30c541b082fe968f23f41484aa18b3614da069c0d101a600aa454cc1911522cca44bcad3158e225c5504b298d724faa545c22b070527ce265816e93db21744a1415f82b60584015415982be056401549e38dd617a22e7d2f70b9d1b4e0bf81d30da604dc18a4909970a2ac419b8b808cfb242433e846e927b17dc2fc893c87cb50e422586cc8423098c1f2410ba6da3032054cd050152042c2ad94a08183084406088ee939b02bc1e0497592ea2f0a4b0c5570cd923ee18885d6837b06f41f048f380423aaa00bc753002d0f4655e8bb3066e2e7a0bfc43f13c5042e05483d102fe042c3a985db139a005e67780170aae1ac246acc852aa632f217ec4cd09962cb2085c17f05fa042c05483d1271a0474915824301524ec41ea950d01ea4c6a421c961199e32f42638b628d670cf42cf443d801e10f447e410b8d660bf40bf810b06f2047467793a9292a27b427a8333015234142c7893f1a66189a085c7db0d660bf40bf810a886b00641e0410b87aa3414677811d292a0ccc2b98581021633cc97d843506d51b2e2058bbc8d67341447982fd02fe182c0838f9921a641442a080330872273c8649177211110f6738843c8d0705b477644ab8bfa498a1eecff90587418c16190b487973f9c86990c719ee422217ec2fd022a1b2c1e583dd05fa045436583cb02fe189c39089ca87bb1ccc4e543cb879e0bf404586cb02fe085c08a8117008602a41ee871d0e6617f40e983cb07a2273438f8e3518220bdc5b043cb87920f742fc817f07950f7617e808b0d9605fc10b8115022e010c0548d050c164dd431387210e9a074c4e6938d07ba23cc925849ba112434c82884ab218d0f76477871f15160dac17b8c108797341430588f32496422486490d320a2431c2b8884285fb4dbc1e782fd24da17f468292630e560ccc17e85f902fe0f241e543d182fe2f7217ec3c9015234140bf8cef24da4dd4313874d26de0bf42ac809101164e344e68759138e0f2c199932f01ee1c7c6148c628797341430588f32496434c7f390c9218e42242b8883685fb4e342f48f431a124cbc46a4189978e2adc5cc94171785) (ReplayFast.packedGroup 6 0xf4455f841b16f50a6e29a89511546102a12dc0dd143230d2068c0690882123402b8115022e022c04a81c301a211fc12d825911b6034c39791cb026e0f246728c6284b7015c02184410116034423f8069091a045408b809500d61a3c06185d7053612241e4825b0cd2198433385e71302252c5e28d0f1d7a4bd448490cc84b70c54369825f0369076e3099028813b078c0ed81d280d701a402b804300d6027408b91ed00d2015c021806b013a123408a8117012a518403c83cf09120f2412d945f2496501c2138527154648d424388ea84b7015c021806b013a045408b809528c2096c340871f0cae00ac1ef8163016202cc3158413064a0b9446d8b3b23964c1a172c521187a13942f38607096a210c1a24069879e0b9402b8441011601a408a811700860ca41ba8365025e058a194c8d70651109e08a811706f6137c5dd432980ae045408b8e5f218e137c2138259065223fa213c057022e045472f812f0086034c0b142e580ae110408b811500d20de4097804305ca0d940b14345a1fe26bca6442e580f20b944a38963121a0d1477642e580ae110408b811506f2022c04a80430e3e0b9422080570086045c08a806906f204bc045802b07be27e421384df012a179c0e580af23ee4cbc1e08c2916f9109e02b8117022a0de409784df00861c2c983802b0e4a072c0588426830300fc95640698882022c02b8095008601e40348367070e38d438e8bd917be060449d80af1a0524ee034805706ca535a47fc93b12c624344a0833b1db1060618780ff06b251d471a871d0e360e1c04a88ff015e06025efc057088201a41ba80ff06ce0d9471a871b0e3a0d64a3a8bd9070e045c045804317be025447f80af03020c0459d4181970e4bd42b7413b83020f242404137826e04ea5efc0dd186a286423c86ca97b302542f349f7a89a1252470cc470bcd01a62208057012a01e403488d721a6431c866832921aa184c6298c8d11c22bda194d2bd2a0d01a6220808b00d2015c08b809506520b965ec8057008601e461a818705ca30a466b452b8c264352194cbd900ae045c02192bd012a30d42f38bdd065214aa341c3c91b050b9666e8c8d15ee1a0c664406980f2015c021811517b2034408b809506d20d7c2f382e500d2235c86990cd21aa25563098bc480d302540ea871f12c62574486895500d2251a172c25b13ee1c7c29282bf05c92f661bc88d71cbd283ea54905089af0e7c30984d6912f4374a5490588883283c02b4247848e110423088968e5f1cbc39086b097ab406c228902297770b947144b918e961ac24bdc53f12f52e3e7698a98886f431c82890c921122e3c21b4a97952e31a25c4cbd517ae10845254b83894a1122567cd05007e00ec7e94a97a3f62a1420e8cb295232eec5e2841f14910c7e209831f082128be38292ca9333437482c91051e26408247aca3311ea28ba485c8512639162660e8a5a892f28b457b842115e90e561bc86810b790e4e65d80be843b010465841898e9619ea08fd051043a435a048cd59280d01a63a38bd880af0f3c048804707a601a41b283870312236c06f851f00ae50c424491cb16222f7c0b192431216102c1ca40578122236c1e9806906ea0e4c02b80ff049249b41ac8671170e047c685405780d20d640488047176e0e4c02b88db07a62a5c08f439594962e245eb8bd514262e4208fcb87240e327434b8bc681230f241e9806906ca0e1c1b38375072606242c48497170634d454889990122022c71a80ff0492047c936871b0ce203cc47f90b3072a2b3a548c35900d1266662c8915170e501c13e90b2893312645dc48199b4a396424ec46313310a6e34088fe80d30f241e783d305361a3c1c98589093a01a49368819246901a61c9829b0d1e0f4c1e783c90b121274023809d176e01a24bdc56b00764ff240cc6811e19127686a8fe7218e433486990c90a8a184c24e45899706199469a858910323fa401c90529033010467145899a460e7c40f88170f8a1d9c54885890c9315ac82a43418682125214dc39307a60f3c1e48d3f020e30a414d4341905a19246c1429ba1aa3f9c86390cd21a625ec01d92170c2620641a08899053534fe1c98c2900ad34d65c18c590c2634ce8308d259c9e439202bc3c9079e0f4c86a8fe7218e4334869897b2192125c01d92170ad6011c40a8819013a1d8c44c805707660a6e14d83f70c52428a691d0531eea4362672c02d25e9335e86a90cd0c26434a65dd4070c5130f661e8314996300e401e8fd698d32a0c658841f19ad260688a902920c2260484c4391982a0e446094c59937e339260ecc1b084230725cdcc1715962ffc4bc8c12952f2c4404e8067152d2e3e8e09496970736c462c4b7b95722e6c19b8bae9557133c55546a7a1ae406423190c68bc31a9c35585bd0bc10bce29f82f2890f431c80c8459219d01a60348487246927fe65e8a7d084232fa475d00f11d512ae71c8e690b7639ba237c9c7142d0e4e1e9839287c711bc9aa4393a2e232ec3478c690cce14843a583672a9a27c41f183cf13fe2dbc5bd890911c612ac1c98fdb20924efc6804b1b96362e2c5c7877517052dee7fa905f236631625b7ced31d05290e5b78a43083a2dea687c79f082d341e30282e69a0b3fa401b901a99cb4164a5190dc99c700ec7ed4ccf978a29242108bc2997732ec0c491cc9977)) (q (ReplayFast.packedGroup 6 0x25fc8c38999038612d40c585db21a6431c80c853f029e2a8c86749cd854e489a364c019038d13c625a82a70406514c47f8cef0d9213c2491c6b9124526fe54180c916c526ee0548d5119b5266625a862292c7514c101465d8e821a6a274cc0318460ce45f644b58b4e197427485550406514c06f84b5002631944b1861b0c3a0c3c180926f091616445f4840a92c7080ca2989bd0d934ccc913465d89d21974101818b219a431c7cc90891fce01744dd85490cef0c3c86b465da3fe13a610184e9053e514ca8a9227060649ba274c20312fe466c632829f0cba1b2430e8095091e164c1e3867724fa0c5448a84e909622662364d453137a2e1c99989628cbb080c632897f24b6025406d9555172e2784364861b0a9e187432e858b0d1a16f44f182228cbb0c541af865c8d93080c14f897f012a123c1e3927d122a4334874910320b240847d0805f2a451366266816e86a74d941a9423f8d9a02fc36442038406123426c82a7047d0d3634b853d0699036602680d8921b2ffc5658b3318323034a7e8c16847f08fc486443587d610d2486c4d9121a13c22cfcbad178e2adc2418bbf0b3e2ef226cc5a70b4613624a8c387185113661018387185213620ffca8914fa29b45338a7f03fe2a0226cc09509b2250452446778c36162c5c08a9e89b3080c33b83c70a9e025406d8a8d09b252b42f485c316f919de2d185a70ced24f662d8337193119de33b823f847e30a233bc90d040613e430589411fce431c86a90cd0a8a19da486c203012a328239ac4770e6920e657c8ad515c62aa43a180e7124d08fe1c38203840608fc3edc095002a1d4c49e86268e5f025400a85f70bf22b02323c6471915197e32f8ca4886f2b34601833717d90f2e59080c9149108fe2d18203840610dc11f82a7185108fe1e585d104060a9c4a8820307961d6c8f5820b233608fc2e882a7086e025467783d526ea54d41d485fb0e5d0f2e31182038b4e080a17dcfd3021a4082101c2fb0ba210dc6148951086e0bec30e8c29078e0f2c21b809506ca47ac1b383010416080c93e890c87971f6c1e382fb086e0f2c46b81d509290f2e30e861b012a47ac105927d10720f2a4d5ce4f1fb520e61ac8cec8fb70bec21b8c290c3a02547194775a05240541638fd2863f3e6c0c7901a85f710dc04a85a70b26166c4de83c705f61dd418f8301065e235c3ad836506ce467c59d431f937a1dd404a90b3137e30a41c9831f12290bee21b89bd23fa1dd404a82fb0ade24548cf875b18511dd68e98e430eb654d217dd1fd05f6189686e849b9c9e416217dc9bd012a005424d88d70fb60cbc17d89ab24ba0a6a24dc75b10924e4a21bc437093613c61538774893710dc1538839257a182c24d4437907210dc4a085a70b2618948ee861d0a9e186c2c18095002a0f1c50c8b7d0b8213c44e64a199072169c2c98625086e0f1c30e809523d6082c93e8a1916fa3b4c2e083f10022480a21bc5a71072025495e83c7219a24541fb84368c4b20e42a7861b0b06025400a8a4512823d0c676862506ba2732522c5c30a9e025466680db06c617a241cc8390c45274e58d8d4e939b29cc54389cd14cd20e641c89411925273638a8a649073169c8ff95148f1f0324374c6e9167e2a9c19d8b588eeb02543058b4713a62922060c32f065a1a2410c85c101811cc65e18bc916421dd45d3472f86ce1cbc1ac83670f1e291441c80c916461cc43ba8ba890732cac19d8b1e81b3036400c89cc8e6310749cc878b0bd620e443b8b1d0e622e745ca49d39756274c0868fb319ee3e224e9cf611ff600d44e98fe097573ed40868ffe973302e40e949d38ada3ffc4e98ffa96f74484896902f108a446a591c36706b22c8a5a3d129223a427467b8ffc96770c04197890c8f6f1d043db4b3799162cdc66c4a4fa54a304a522ca45149d288e11b822d14452cd68908e4f20d92c8e5ca8bab14a22f4c6c08be2963b2c8c3988b1c963734e44494b038c56035a570c5b7088d2a7e2c5850c935723ac4d5841d17e62f4250cd0cd245e2962030cf5f00c23e8a507caf7145a107c57649f996ba032453e46db8ad61b6a4c0c211168d258e913878292a30d941b383591635251e20b81012649250691790cc927713cc29b490d8e5e2f1c19d8b9891ff025406d48eb944a293c19e8a468f1f2e7c19d8be08e5f2af45128a9f15861e3c55c471f8aee317a369ca0f218d0e76005839c8d6b526491e46559f523dc41648f5e810300d404045358abe47f2295cedf191912d602880de88831e7c1a3442791fa4c921efc5f11e490d162e990d485e703dc9b242e59d7a2f1214dc79f0821096e6358d0c843b15042b6865483bb29cc20f8c8282ff2cd40d68bf8826f106c6d7412f843a099a08bc415252503460f281dd03a502c629590d280af0f4c02b406b91ea108458140698d6a426202bc44100d201ac02b811723d901ae1e7806a8117184c888406b80ae110408a811700d21a3c02180d100d6058caab952b025e39ec1318e631d0e39641798e5e80d701a40688441091a015c08b808b00d6010c24483c90162236c39791cb19ce037c28d825b0d0234b2058c057022a045c04a8043026e19a433080c30bae0374570825b016202cc05a8d0f05c904de02b80c30bae045408b809500860a6c8e58315005a04dc01583df016202cc172817e8653) (ReplayFast.packedGroup 6 0xcf42514441812a1102273c5c112ad00068bd80010ba61cfc2f886b90d7a1a4c27346bd8d721cfca2e889f118e185434b86e084670dbc35e4137976a2ecc5d78233026d27ee2418b628d7b1af42758d8893ab123c55449d38aae259c03149c5938a3d1a4b3c5bf140d1b26a9d86c90e3d24ee04b81a3033a2c0a134c54b006609a2203cdb31a9e373ca3984071de923de02281a52a55232e2a089d28f0f1a045c8439d8f0e470a040c39d0101214e2528852910f23f4a9d4867a5fa488238aca3519150e0e38a838289e71bdc376866709e616aa2e6c0150026006caaa85cc8b8f2a8c0e94451948a114454743db8542015a1bdc2bf057214942e3837b07b5213e4f887068e271c4c99445038e9a154437585dd0c36275449d41bb8ab606eca798a1a89c3434480c8fe7218e42e446590d68377156c0dd804700aa0c041b080b513f623da0ddc55b0376170c9868361131510be1b08ccc84cb17742ef868882ab1cec119850310ea2174a2388bb04ca19cc710948712ce1384427807d0a7a353c095815483fb19cc35b842f2696216c42e8867110e07f49704b738b822dca64cc0972676015c08e4c6b812e015c0904c69a8820cbc31f8536856b16d415a428f851e322c1188af4851f08e4147482f812e02544174c6586321efa631c3791526397a62fc099266d0586208841704320582082ce4f21c5019e03381048283084c0a042e585ca2e1a62dcf4d21c93166041923f1b65192e38d864a888317942e0844098af02cc9d24c55a20241647d0926b21d12bae67085d319b90ef61ea849514020ef45754aa388f22a8a61bc031248130d61c5805f234530762a1853b222d16362b6827e848738dc2c64097a6de025c12181e718ad30060f692ca9033397c40c8e908487025c1214bf388162fae2258314941b31541544243823a090c0908a0d292a25fc0258c34907731346608339190917662ec883a9687133c5a14be19d823b2a05ec0bd07e12f7e2ad85e497a702a46094bc99836554c60048b5916a2f248a2854322852f2629d853d228d020601a943d01012efe02680dc97770cb4198857f256d1dae2a4876a95b71af456d4bab99aa418429d905e9753183479446d98f42217499086d9288d29a633a8a68828308640a08924974f29cc0b78a8293cf54cc4f38b62832b3f0c0ca4ba5a5da417a5cfd05f2952438a5ccd0e72952418a175d10105d643a25cacfeb1fea277c7f44b8585024f925bfcae91e1526ae4d58fe896f703ec2e094af07e12b965658c1717d645f4609445188ba11448864aa79f3604347f444ab84c612ac73a482990522a9a56ccad915c92de615482a1011e084414a4b6d87a602d236fc7370dbd2d6607e927c887b02a421e4a8fa20e115c8894a0b85b2282a4ccc3d50ae602d22f0c5e1253d254e421899891e30de447844f589ea254a4daca8f13691c2e3858d06955f112c55749138e16244a4e3c9c71a6d27ae1098ba485bb171c16e413384be04ca48ec015012a24724aec015012a27aa25dc015012a2572081c70f0205109621284ba92370e2c48d41d186e60742478c74d11e1007e00f950e864f097c1934b479a3e188a557c13d155d2a3e19e8b7e94870eec5474999a26e393c83d4177948605dc2108a43133205da59fc3c9078e0aa2278d0c71fce428c7cc90d709e2433255ecbe1173e0cec55e4a35946a29ca511c0310f0a118c902856293cf08cc51142dd85ba4d920b0c1611732279a46ec69711b92cee293868529312caea9c82a080ef023c143818300ed2c9e11b937c943b0f3450e490782f61a2634489069647337c20f8cb683bb07746464b1fa9e22d524d6c2db2649040620a8573020111ce7b38fd3204e40744d6900a880b19cc0b6840508e516ee85a909b21e216ec87d4b1d952e39d258dcf911fc604348554b13a20e409422d911291ef23dc1708213186d10fe0f081d9087d17262e4886d20ee14f48394b0187d22e12547c925082d026604c809700ad204e3a7944c837723dc0dd88128fef29cc54387f714fd299623190dc9027204c170469f8e821a7a522d0df21ce114c8704117822e0f5251ed31908aa4d7a2c7c035007e3d92080c413082204042c74a1988ea112a4f1d4b307a9278605c8eaa91eb23d4580841f162527362f8888889e31524278492581fa24924e2c41701fa279a4ccc41b1479258e33a8e5091e72c9c7a348ed888e490c479919c8fbf13cc96445c990da152c2a0914489e3028c24244bf995e334420f8a80896b53dca2343e195ea3f2462843b1801e2de217fc44729a22b82101d18d1bed05de5218a41083e2db20b0c5c107c1053e2e491ee81b3036c0b081df138902d61018493016a0da427840b589e2080c0ae820318ca13c411d925b12fe461c9228177016a053c0f785db271a12d40bc93cb06be0bfc4bf809507aa543467583b101b23d5c18a40b589e2080c0ae80b509e2080c1b2823b279612d44e640b58406123c04a84f1248a08ec0a7925b03de05e4632897f230e070c25a87df07aa33ac632925b12fe461c00a89631332013406c8301151e23b42938b7b197a02d48ce84be93330a9459a8975978634745de4963861e181c1528b35096e25d20a7c4f103d626644b1814f040613c4632823b24b625fc8c393cb096a176c78e8aa3054e102c2c8414f84063194278823b24b6))) (q (q (ReplayFast.packedGroup 6 0x6060c08e59060a060472c83031b4a329c73d82630ada3a4434b862d08b603ba0c0c1e9062206020f4c20d04c50606131831903d20604106ca031d2107a66d282630b0608320c0d467015f098c73181811cbe07a46b78d7904fe39640578da50bea0dd2106c275043608341bc82a71a6206a45594375861e3a420f4c1e906ee3a4418983751b490dde0f48e630076397c0c0853f04c6280c46e8e591122329c183881d10420e821bac1e91cbe06047318263061e0c0474885f51cb107a6731803b018606046f189c71d6a1f0c40e85ae83031ad46d28e870bae030c36b8e6306ee0dd465383051cf607a4748812b0a9246bc40d889d03025244a4746d79b4a398c36b8de3138e3c4ca658a9b1d2220849e68e808daf1b5c73145d79cc635bc2eb86d7861e206235ac30d015e271c6f194a31cc509fe131856d1cc635bc47d8de30bae010443d80af0f7636646bd87c7063209fa306c53f27f917d623189a68487017401a853f0ada090a2d7c53f1a01159e094814c877b15dc35a432388ea348218dc74715150b4e34b8db284f7249420941c59fee043488140598a8618bc018876b235e39b436b86d1102a016440b40a188c600fc1c4862f02520ef46898c7d03021b5c36888151036089c0e287e7113a377c707946302d64dec33a87fd10021fec3f8820511360c8c05085af04f503ae01f84630ed5029e026942880b321144d282270fce383c0d68ddf0c5e04a412b8463007e0e24075834f0b6a21fc02c87ad0ace1ec202cc059014e1d82075c67506e205ac0948257007e0e243fe88010ff61fc445d820511360c6c7a780eb0ace18342d782d30be923a6882810d1ff10036062807b001923963179210914300dc018803f1ec51eb658788c11e9d1dae3b58562873714fc1cd4735a22e18bc860471780be31621dec5430cb64a84689427187aa146c138855307791bfe0188f5a8d9317c416b427f8f7e002c13f40cf80be033a34ed4c9012a293a05cc0b9124a0fc206ec0b303da0372340c1290c5e45ca30ac18f029916fe50d92b6885f23a421740d991ca241a00ec0af01b1003e00e800e89bf02bc26f406f80de282a08fc095023d13de11c84f90f5a025c59344ab8e6a2fa2237c46f2165003e0078a428407080ca4b442f8d0222b21e5c3710e6e19d438b4363a97a1a72193c3cb170d0b8e1138229045628aa166c0211e61047e64c842f0bcd008e27a811f0e021c141e682cd091e16a41c38c630b4e4c742df85310a9e4fb474f91e523ee256c2c185d1078e0d74241829b279223b42288022859b153c08f85a90e021c1437d84f5059a169c98e85bf0a624fb474f91e512b60c9c1e38b2b095609d41718a16864f0f342d392c70a9e0f1c245829b11da2a5c22888d485c70f341718263263a14c42a793ed1d3e47948fb895b078e125423e829b064e036454b84b115c90b8e96589ff0c490b3638287010a9e169c9f68e9f0b06174413082990a2a0c3417192cb197e30346168cc10be21cfc1668615055a228463987d706c627e41674023990a32fc6168a7d046a008a27ac11f0a9e169c74f91e5020e026477184f50532145427b8f992112432c85190c704a601741c680ad156a00d42a4808321ae1de418983090ec2406409490b889ef0a6404b85a90b4e4c74298809915260754413826d12020484125849489eb026408f829f012e3b8c2d485a7263a3424631810723ee52549d4811d276213d414a86c91c7e13dc7b890531c56017c1e3905489ef4ec472784f71f351b2604b8c470dfe1bd434589f689ef393c71f91bb00be0f1c86c435d8e9e120c50f411f8a9e047c98e890b27da16fc27b890b06ba0dd472f849324690d7698e85bf0a9e4fb4348890a823f1b3c305874d0b46164c30d83cd12ba2e0447883d3016a09d494286c904c6140c2db835d244e433c08f90c6976b30a429092349193256c8f288c9068d2ece7d3810d22012e462ac8ee696d753dc1fa4b45968a1d1c39e8cde968b323439c8c90963b002471540cf814a00bc08680cf1d592c0e0218ef895ff043475b48219b4a116473d4327905a0c9c0ea40cf90421d8c02f83f9019e0eca547c63d1545291610c833116d521ae949832e8e67431c04490d68307060c19647218ea62d1210fcc5d066e326a096c515016902be057830d1bc502be0f380af012e036a057c0c3015e35bc7318d690f8620743dd87e703ce0c44025891704c654ac0b18be1024a087c862812d1e7d087e020826308ae319475341e99d22115c73d40af83d2025c0f3848f015d07a60f4821f03ce02ba10fca8f043e083463540af948a1ccc9a080af163907a65478721041a0de41ba83cf0a1607a49618423091a145429c934111ae21ac6f64a8f879e098c13a83cd054d291639987210c4e098c13a88ab87a60f3405a486b84c60de41ba8107012e4bcc46b8d3a8d7741747f982c922210bbe35d82ef278d02264fa8f99006a15542a4839907120c3480c84631156205440f881b0fce1e7444e8a45151e0a64844825300ba3c2c0838941009a0c0485c812910d602243b04ab5853238ac02e9088951f16ac180868f28c642e2522c9f5016a4a1418083171bbe42e250dc0f718d5281e3ac92b892af013c77c46af88220b7420945e38d5e1aa42f1489f8a8a3c2a09bc097012a04dc55a46bd812e025457f8693aa3a) (ReplayFast.packedGroup 6 0x434c8288613119518de58986372046114c81546438eaa1e3c514463b9aba00cc627463796261154230910c8a0340ac34b902686bb2f2c5eb8bb10a02292a057c0af06b918d60578a8e8bc702bc2f14631815e24ea21fc0af087d140e057850289e702bc279462d815e274a315c0af110d058605781608c0f02bc55142ff815e0bfa302c0af1419178605785e08beb02bc3ef44ab815e12aa2ebc0af15c117560578a9e8b8f02bc4c045bf815e2fa2068c0af01a10276057809c8b7b02bc47045b9815e285a2dbc0af17b916be05786868b1702bc37e456f815e28122b2c0af1395153605789d68a2302bc47e4063815e018a287c0af0edd066e057819a89af02bc2de44bb815e1cb224fc0af0ce111fe0578642887302bc315442b815e16da213c0af0b150fee05788a487df02bc30343c5815e0fba111c0af04450886057822083a702bc0e943ad94762d9c5ad87b716c50e360578aa486f31084aa94377815e2c921bac0af0b8d0be671686ad015e0be42d3850d0c7218ec6f880b3061e1c9c15e891106be0d64110875f267a036a17cc55105f21ab41fe88ff0b550d4e24980b306a637c415f4353812e0d7c06d42f98d5a1434296835f0e4d03d622f80f483770a5c0dd42f38c0a4c1a171cfa9031e40a216ec0af0d210b2e2119340858b0264488422b845208ac571809714e50b06331866b0a6d0a8e2d482a88513150ca3f427f891e015a138c48b089502fea0380bf0d5d04562fd9407128d03d622e902a81e70a6493440ad815e0d4a046c08d0351020e1b989cc80d3145402680f323e20864180806923fe0a641968007022a0a6404b8107192610643aa406986020c3c186804d000e03d408a80f901ee03cc10c8213012e22d40348083054e284406f80ad1212433480c8f9921aa428c86990c70062135a056c259012e50c4138408380d2045407b89e280d30c0412c804d120203d408a80f901ee03cc10c820b104e2eec1448c3925a1001e08380f701f204540348259009a2404041827f01e6001c9498c390ae5001e079847f0432041c07b80f9022a01a412c804d1202020c13f821b05f2210418b830f000e095c0568fa70ad63e7212bd1010ad643a2056c107015a445c81390ed218200c46ef805f290502b604b80950ad643bc86490f1203a184c0c786971631001e10d80ad0b5a0a8c12b850f217a430485f80071f2d0a8e16282a31f523e847ce8fab1f2e30746b0838b1d350a8e160910321d243348829021183a0a8a162d115222e1cd481390ed218230746ef838b1c150b061608c1d0a7a4462160c00721de432480e8613031e345a003c00721aa446481482a3831e1a5c61b40078c26371c7ad888b00621f9c8158007202d02b62dc8125015909fe057830f04360494105821313d61444a5985250aca0c3418080ad815a3ea47d38fa11f3a3eac7cb8f91183a16d41c58d6104ae3a6a056c0ad2202440c87490cd217e441485b90ab183a16d41c58e9b05a5083e231805913524352056d1ef041e43dc81390ed216202b401882551869083e107861321aa446481483ad21dd083e151827f2146432410790ca8547446481490ef0a7a1bfa13fcc1d1b8e345c445818f0ec6407c6ab901c84370a648ff408380d20c3c0418069009a03d408a80f901e60864109821b01be0a9c1e68069009a084c10c80f301f2045407a80830436037c15385990e660454041806904b2013448088270426086407980f901ea086c06f841923e2098e04b8a9284a7094c6218aee84a724f4585421b84b2025c28d85610aaa0f541e08489061a09c2041c30100d30254041806905e603dc08a82dd01e60b0410d829f01ee01a417980f3043227ac1298841057214b428e80f308fe219418a425381ee01a407983510571086e057827e810701a408a80c301064164830905f0c2603dc15580f9012a086c16582a30faa2e4c6408bce8107053c12880f301ee045403482f30b5a02fc15c82ab104603e404a8107010634bc7d48fa71f423e7c309838d06a2086c7cb82a31f0e2e4c5e7856d1c8a3f2c1fd888b1122223c3f2887f108e226431a86310856175439d88d0829f151c2a09114810701a408a814f04a6020c02e821b2131094e08a810704a6086c979909084a7184c04a821b05462f1210dc2f30a4a082c15485be829f03cc07b80f500d20bcc29282b901f20d44041805f00ba43b484b83c1105a27aa041c107237501a608a80f901ee082c083856f2812098c0a78b5300d216fc2b985251366017c10d80330872020c30987790ec6355c8f790f88437098c07b80690ae626cc10585bf0a4a15bc0a78b5301f203cc0839061209a184c10783f120ad01a608a94090ade053c5a98263012a041c03482530ada017410d9061209a545c309853b1b8e16d45a8895f0976273c445804f10fe2404018900b060604d4827863720b5086e08388de829f02bc1318115281215bc07c80f701e6082c1098095020e109c034805d04360f144d9814f129a00cc04187790ec6127c85482c521f1086e057811528122d4413180f70416084c2138107078e2ba410d414f815e053c1f885c504ff1a444284263822a5024083826304fe2d4410d805f078e26ca13fc3cd04c70454154421baa2e38ac2a69060841b26d456c8b0483d30b8c51c88288303026409040af9cbe060474383cd015d)) (q (ReplayFast.packedGroup 6 0x100c51d848316c611545aa811909162aa4994880b11760cf40b7816b10d2064c2308b5c88ab04642418b630e82100c51d84550eb62c842e28aa9126e2d6c20e94db10e21f742e387f31681171e4c481d51d922ce222ac45509162aa222acb65164204642418b63080628ec2108ea110e21f7443a88bb0f421d0422a8b4122fa349c9dc8f4e88ab26240ea92df1671100e2018119012a2d9439f80971552120c6628c9f164248245aa81cb0be9100e2418b630806025c554811912f238d45aa4403812e2aa408c848316c625e45aa8403012a2d9438e8751193e2da45ad85ef0ed22cca201c0971552046445388791d4227ea0d9c097155104662e38b5503662aa408c8b650bf2100c5a0833707ea202c42e816b16ce05bc014848916ba2d7c22a89428b8f2d9ca188a3b16ba17e408c8b651666477c264440388062d9c2e585f9023213e42018b330a5f171c264c36716d1100e5aa8b670bf22d7459085a90a424ac45b441b389262d9a08ccb67099206cc5ad85fb023106ce2648095147617e45b3841d0a5e01e459084031a8e169c0d982a7041621c413a87dd0c662ce44be8ac925d114be04a8a3b0bf2107411b92370bd621dc59081b38bf2025451d823716ce100c0d98b68899313245ad8b550bf22d9c49585a30a5e19f4054c0a924bd132604a8a3b0bf2107426445f996c612345b345c58b8a2ccc27c9453012e28ec2e38ef716d117d6118833d2ac6203c43c8b6301524b022e5d4311475171e5b28b630842174c36785e7220517169b58b628a1f2f2c5d78bd115721acc5e64151a19a3e8481090dd02a243f20f1c1e30a1d16ae6458c510672336225dc341100d12ae0198b74842b12ac2df84bb133e11dc10a45a5a18e414486b89b1203115fe76c866a8a07025400a88f884fb4f8413e44c18dd61bd428185f48107208c04143cb90460f2a1b1c82306c5016641180588143208c05041fd904607f225bc8231751129641192c483a3208c0e843f190462c3a1f6c82329810fa641187b087cb208ca2e43db90461ed21dfc82327a10d4641187ae840b208c102434190461dc2161c8230f650a4e41188d0849f208c44441ef904622120f2c6f90dde08820ded02908be44420ddd0cd2042095c7d090e92ade51c20dcc1b919fe414a0dcc041007a406a099c13311dd066e0d282a882bf0b7c2e341578a220a4a07dca3d17aa4c62047c1bb22e100660ab809501f62c0c16180150792271404781b9003233a41f48417041602e60af81ee80330b0c07d83c9138a023c0dc85c1012a055c05c8393160617a42ad8ca30a260fc44f0801903364dd497481bd0e4207942588b9a83cb1a740b08ed2837b170404a82c307e203ec58183c9138a023c0dc815713c2066c58885e90ab62caa0b0cb370666072419e95451459023e04782c301f60f244e285c102ae02e41c985d100ae122c1f2873081730e4caad80b8811f025407d83c90726055c2e08ca3058600549ba809b011e082c1278417017316ac1f6408f811e170404981bd06d60f241c985db02c21b34a1c813f01720dd20abc1570b82328c16194b709c9055e07d83c90b822e442f4855b19464e3428982c303d607940b08a8d094a33bc0ab86cb0792026c59583bf06822dea07dcb910b8217a4651938d058603ea175c4c1191503ee1ea80b500ea33bc0ab94b716e20a4414980fb27c251e4973835126861252161c5c10bf617f430d83ed0b8a18a405e91ef13c20b0c2528b910a2617a42ad82eb16e22662175c61b239600642fe85fb0e3a15941e483db0b960bac1ebc1eb08450bae2058b9f17320bac34b8b8e85d7025417581c9117a2a3461e43af8bfa2cec93980b4858715fc04a80150bf21c942e085fb07da02f425b83af23de18a430d85ed07ae17a42ad85a51da612c45d285ab03921a5c16195588b574f7c546848307ca0daa2d2c095182e30646058a590e6e370c60993df151a123c486457f812a00542fc87250b8217ec1f680bd096e0ebc30d91ca82c305847a345138aae25ca275c60b052e414c324883688db02741b5442b83ce54aa1f1c48319710e0698e8ca30b261d345c0861b08550be62a4856324ea205c289888c85e7111c92184d529250b862bf83e2858b16e42f342538aa21ab42d5421f88da111a107cb4b253a112208fc37118de31d463d8c7118f231dc1c084eb0d6e17bc76b41198b464dd208ac3c7079a04545b64027804e2ef207bc0070241009e3438027185a083c04c811901ee041c7cc821f05c20b14844811f0a2a017486a889f218d087e04c811905020a0c7168997079a1b4a08cc09904a60464125821e84a719c41be809704a61984334866705f20bca10fc097047a230c1be85a504a64fe4333821e841f32643438c2d0132083a10fc80f043e4b52107c691012e540404b933d0d221ad414086af012a083c80792e706a24f82107c097267a1a4435a82810d5e208c36b92e7082a4f8408f8b150dfa42e486b90191f32431c094820e8dfb16941b0821f24bd1abe35790cc8daf025480746b581ee0b8405382c48d5f554c2d246918132389a2a6cac10a990b1607b8ce7058a0b8210fc37d0d220cdc5a1821e8d232aac58645a58b4a2c1a27ec5d309f91a1e64280ff185919c607b828111b2244c67382e10e1602642aa891086371b248fc831a8cd7432486a90cd1f32) (q (ReplayFast.packedGroup 6 0xb96172833f00e60f341a68325137211e413d434d867e0c521a2c3d305e6155414c92030436488c07980110d5a0d1468584f0868b01cc4d68344867f0cfc33f82f2867f0a64179d051079a4a52172c19d05ca15dc5d08299031640641799051219e359486b42f38aee2e84172829902fa2faa172c57717420a64104817d043206741f783cd04f7414486384872951097e3a186a31c2a220a0f6c0410b1d079e01f803d1cad047e08f8c3a830b1a3c4f28a090ca232dc20e8cda81af139c84a84108117013c1e7811c809f0f3c027406d8116443a027c18506d201b42f3806d030a0da41e685150552013c41a83c305ca418488a90ef1f5243540c186da80db035c0c2806d2765061612f80da80db0f3406b851505520e1c246825f002a013c41a80c307863d749d891ad0906123c311851d05e601b40f69493059609ec1a6406d80da13548f340d784be38c41e680d72762188a06bc25f12ae097c00a804f030a0e3406b92bf0a3e079c510931f2955079e0278bef0899035e1e1825f079a0cbc0278835067e079c06b863108450e361e6838c830b0f340c2838d8a2a0aa20c2c3c3009e20d41e6838d1dfe14540c281e70c6106164f887190e4612542158d830902082410c818523d6137c46b857e871b1c64392825f0786104454b838d009e20d41e689f1092a11ac0dd438d84be013c41a83cd091625fc7ae851f067e0e34921823b29250cfe2278975067d097e28a825e86bb01a4090425f84be0f341e1839d06d20aa404a8107162a39241ae439d879a013c41a82a92762025408383c305ca2eac86a818320c244548778fa900661c5a12fd3b1079a013c28a82a9070e092c24680970786482ca4a8c6b073a235c5dd825f16610e761258c6b000e19aa1aed2f518a90d361ae850f152244ec87e845b20410cfe820912722b23f048ae834d22bd0cbe48a8d8b199d0c7666f842119b500261648008862f253c17342f196462a22156c77905271f1c3f38d9b27e90a1e3c1869c83c71f9414941b5a77622a206ec04f01b9061e6ab83f9063a2092004c10d0a8e53948c287c300120e72060cc6d00862ffc06080431095030621e8c1700870eb402186228127118c8714043895a0eb404983a309920d7c4898317012a070c2e893770a52061c88b86990182030c0f38501036a010c88241b585523eac1308301031e00c416790c50fb204a4406814d0f2a1e5c3f387f505e20cfc156945b144d03062568187075a024c1d184c906be244c9bb8529062e025400a81c32ab20f74136826f061a0c0428080c1218a00dc5db81291f56063c0a687950fce0bc415688e9144d061e1d183ad099212b41af891326ee024c18b8095002a070c34b81872ab22e94136826f061a0c0428090c1018200dc0948ddf176e1fac7d3879b0c29061e1d680930d2e12b426483170746070c0f381ed0a02443c2308187008644020c3c2a91f4e0c0401888e52181010e0f693b318da10f404a804307923be46c581608307446434b911481270e8c1d684c9087a12b41af818305420a1c1548913012a005404981b5065e061c61c868308ea120c5ac809503c50cbe154809305420a1c4898095002a33bc456832f064a2cfc5ac8095002a0aa404981b5093e078e0f180950c464ddc0e484b0893f0aa415082410872127c50e8ba511c626ac72784ea865f0c540f593b30929060e1d183ad09920da421e84ad04da09bc1868301030617142fa857d0b8e0a5c677832e8afb20b41e0857d10d517d604a801519de188c45683eb0bd1171e2e385cba0423e84882910121d2063c018853d2481171e1368095002a33bc31188ad13160fac0e445c587460da41d6826f0a5f1d6404a80151882188a294d0b10d2e42d2264cc6d087a2a4a256c3ad087a0da4311855708ab176c33643a3874610f61d687da88072b0c19e8bb8875b169c2d183a398da30a21a2d3f105b90a961b288d6851705b48de4183850e060a0d9c1ad055a24e20b7c00115c605bc695880f10f206cc9468af483672b2c2e9800115c605bc6958809115e14a457786510327123457c416f89a22bba0b5ccb519561acc656412d8b4e04b41524155a7be0466614859e8153168c3ed4001964200040b58b5f023205545aa816f16c602a45b2843b074606cc51d40a982aa2d54000811902d62d7c339816f16c613dc728874322ce202c45d86a30a7a1fc442e8e3b0c16025451d8713083a2aa40c980a91681064ea1993470ada3914032918b076505be0aa8b5513aa04640b58b5f0d662d720aac0011666055451d80951dc62d945b485e7068905560b58b5f02321714554800102de2d943ad88bd16c60d9c5b4893702aa10745ad416f870e182c2974001823205bc5aa828b1682064c5b28b2113120d6459c8b4916660004264428b82de2d5408c833b0b8a2aa20c9c19302de2d543ad809502321a3c59088bd0b4e24dc15380790759064e13a816f16aa1d6c08c816b16be19cc59088bd13120d641b38b63126e2ce45a48b690e820a2c5ad416f82320ce419e8b4115522c84054848f16c502a604b8a3b01520de45b240a9812e28ec0bd892b0b4e554c20e8b5b0bf602a4132862082d704642018a3b09062d8c22a8b5509162aa419e8979087605bc20e8b6516b60edc6c5819302d62d020c9c3b70bf61a2c6c18843087a12b43a6822082d7) (ReplayFast.packedGroup 6 0x2bba08fc3852616096a05cc4d127ad019e2c98aa08073019c801803920e1019e02088b280534b2c322840a804b05b40144021888e149c224801b078200843208139027a358c10f93ab1efe009454b8067141202e426d92ca8173472426e80d10282162a033c6410a5a0e042ed83d519e6132c03385650929009622484470a4e006c1e0852d00420fcc32081391ac63dec012895b0bb60cc42469213091e20cc14a93fb15262df2012c4492aaa111c00d80210c8204f46b1842d002a05dc01282210e9e1d7424781dd141e08c4282850902a202e40004025888e14b4224802107e605dc25f852700360f04320851f027204f46b193ab1efe3dec21680150e3a18242478a0f004a0da4120848d0b9a1b9c16f84bd155e0cd42dd836503fe2ca45a28a7b28b6047c40788051a3505de22386411ac61d64419848f0bae083c1208025800254cc2eb8d63275605dc38381bb097e06bc2eb81bb141e0bfc22384490c82147c2968139027a358c7bd801506ce07741b6848d0a0e11fc16f80e1066a2674a0884bb004906ee22386411ac620cc283820e82ef111c296844900420004a9986410a3e149c09e8d631ef610b400a84e327be0dac0a886c710660af20a8cb45097e07741c2880f100a128417841418bfa17ec94e413f8d5a143209ac519041a106c4db412b86d20002077c7430e7e3012071c73d081e392a055c29b082618f431f814080d705dc0a5806a80a31aac37b948c807b02ac07183130a2a00f41e38051074100f628a90dd01c60c4c88290cd00a600f47d090e901de0a648488429074503be0718313220a145486e803d1f42433488082570d2e15a2071c0e302564084029803d219a0d14225847521d211ac7d0818f00620e743bc81bb0ec60a648eb909081c700f47d0812b2042014c8668345089611d4874805f031e4164071891f21b9038e50e80528157014c01e80e30551014e05580530cfe038e1e6862480a702ac1e690dd00a604ac81093a108c64f3488240ab8156038c1e1862481c702ac880803d078604fa055c0ef015640840299105069a2992055c05301de0c3c810910120b21504128803d1f4243a402f838b006204ac2168e731aba315431d87bb0f861ef41178147031a1d8c3bf87670ec2101c07180ab014a0f6a077d10100a604ac216803d1f42050c09a830d20b200cc2a090cd093643741e190e901de44142348d2110ae11ac23b84790906122c244830b10ea21bc28b833125562af2077c6971ee90146882805104b2440409583c321ba117414e90fe80a70544810838d22020e8402983c30626433412b9105060e1a5c077862f217d014e0a89021071a0e840299101025604d482c90cd04d24414690847708f2122c244830b06620a940b142698a8204ac01e8fa104d21a5c3e087bd113a1d9ca3182d3217e286487443a1a20200f41d0438d82a240841e6830d21ba41641ee8ef12209054601e8fa102a2063c8664151825600f47d0803102a21e640a98129217e112c2458aba86a321741a8434da20a00f41e183cd219a440434b85ca82a3054440d87c1007a3e8482c834d1aba0e921a6c91721b9054640d877d007a3e84018830f220a05441e190e90f0a43320a8c56321b904ae0958151071a440488290590a9600f47d090cd093609a486e87bd0ece0b4c1a6438da1fa04ac8828151079a437422b83cd112d05460a8830d204105460958151079a0e320a8c03d2202145409f412ba1fa04ac0a883112042116428a90dc82a30544188902082a300f47d09059006643340a1818f02a20f34880883d0f861dfc77a834c825704ac81092bb07bb4374a54831320b104ae87e812b007a3e8401890cd031e054c3cb877b07ba44046ed8ef5069a43721eec03d078e0e761ce8fa0874b0f34880403d879e43341d2902121ba0f4c880803d217e0f7488286971c450f7686e830f093500f686e849b007a0c24882403da1ba0e9481083d3220200fc231803c874b0f3c86e83a5220a0c4c24d43a5834a0f4c88083a5067e42448668a0307450e961e7862487470c1c85f413f8742160c1ea825921ba04fc81080510626441422e845721fe43f414ec475026a11242548b83143242fc8828583219a280c84889e9124a15bc3e681632396135424a413f8b060f547d090dd08c6116488290fd0646433409f829c874343747d08035007b43741d090210a7e52a482c90cd05f2441418490bf02522e8c6ed818b1f42015c19f803d21210be634b82f88743437429f83a12952206c82c889d060e0c4c85f91050c5e3734866438da20a0f4c86e90fd08b204ac7d089a921990d167d08031031e0d141549059071a43746b487c30efe0f1c1cecef521d10e361d283458a2a0d121a6c3c321d10d167d0829da17e43740c789a5061e441201ed0bf02520c6401e8fa10062063c02e82930ef2021201ed0bf063204a414e9059007a1efc8829467063243746b483450f750a7614e9101217e0d345019104869b160c13a830f05410d163e38df7079243a219fc099176d0cae965925508a10c9629885230bc9045e1ea811729650bce04c8441076e54a2172c4f703e22d5a035c06b11e9022614c831480e715dc03982f30b4e488c86380890ced01ce1a280730d5a16f44ad847d06561a32039c3450a9e0cfc03982e5132e0a6410d922301e60c942f1870509c1))))) (q (q (q (ReplayFast.packedGroup 6 0x7f209dc25d06f504c630884b681c71d2c427408f843218d2030c04b0c610116104860680570054a3b8045034a0c34030836906ca056c1af843f03b207ac0f0802b07a6179c00c821726f207fa030c1a5061a51dc022805311ee0ec40b1842307920f4c595813100c2123421787db05c20a54a0385e70e0a465c54b895280c301140d2816302620c340298b2b08460b2c1d888f706220054a3b8079011e018438286f10df60b348cb821101c60a54456868518720cac62440e3a792038a047c3d3061a01140d28053070e0d6424a81c702761a0c38d87230e5628fc5bc4061808a06940b1813107a60f240ca808f017e0184a5b85e6832b0dac18183570e461c9410b82c481c726ac3218b6e811f038c9fd808f243e2cac02940e380a6038c16d808f1655038e0d285c305760d7c2114061834a050c03c819503f21d340718061007907fe1eb836b097203044b68b3483f31c6c2dc875e832b014c9a68a97007901860e4833302c20652029c05303f201848b883d3079e015c67781a50926122c0c58bc703fe4d0c225840b04f62e7c34b8b9883ff2fac0ff405381320f3c8b8806100ae014c0d2848f09162fcc5c441ff8b92102c2c89019218e07ee7dd90ce83f3015c04b838728a6333c029406180ae155c249806083eb14b431f8ca8839b178404a80150aae4e342f4862d1be1064eaac8fe682df032454285d31511046e5758c1681ff046c0b78af501fe2b8c0c9941324bd064e0b780e3032608f40e680ff15c605bcaa98af4832728b457b80ff15c60de457a40ff959605bc57a811b15f6038c57b80ff145a4d4c1b2800081ff03fc0fc81f50002046c57d80e315ee2b2c0c98ad483f309240e641f58492046c57d80e315ee2b2c0b78af5039a08b426785d309fa1c441aa41cd82de2bd40718c5f15f905be08d80e302de179c516813900022bec57b8acb01b648020b7d5050272046c57d80e302de2bda0ccc1390002038c57b811b15f61ce457c8aef09a219442418af1283222e44578dab159504e609c836515c5064e8bd81988273038c57b811b15f61ce41be8acb0ba6073451682350af2202c40488bb115e120c2468af115f22bbc33992b30ca204e437081930e22185a0e6c11b1596038c2f38241013203de07b811c83330d6c56f411b81c62bdc1b38ae302360da43a780012622203c40281990496120c4a2850b15e22bcc57784bd121e0d8456f419995960d9c57180e315ee046c1b480012622203c3d5880b1176217411581f515f2043c3a38a2d01b603242418af115de19cc0fd81930d360734720819903f2116c23841cd88c2114c0e681f908e107ee06487ab124e47a480281fb08c20732087c36715c62bbc0ff810f15e907fe0ff866706d200041068af901c62bdc1b38ae30e8e19345659311101622ec2418af10ce61a6c2c18ab710d22b5c5168913107108361b4800106ce2b8c0718af72622202c45d866715f219343a3848315e219cc34d8193145a07fe381881283ef2e1454941f5891a046e1b4800115de2bd41b3928915c5038e0718095145a046c57a836706ca0d645658afb000231fc56f411b81c609349bc84bd15de123457c8095145a0d9c1b2835915962bec0008adf01921cdc32895330235038e0718af515c62bbc0fa92b115f507d60718aef15ea2b8c087c36925120002071c1f501c6531457640e381c6004c0fa862281c7025451680e907ee2b8c2468af90e8607d456580e300020324087807907aa120c94980b481c702545168235151a0da49d98aef15e62bec25e865101c507d62d38ab68327041c305849703262b2c571874703ea000411a861301924c141309311100e1f7440787910c1e182c2c181f7156e039c3b9936712c907d6083860b092e2b8c565848d06d22be457d81f703ea0d7c56f41f7956e041c24b8a0f09062bc456a8b850ce62b8c11a868f15262b5c0fb8e0502ea09d427741f795aa160c3478a9303fe041c571874327ca283c57681f705d107fe57182351c0a203c43c874327ca2bb450394db15e907de03c82a683770f340c24187892e4fdc19e8a35166d0616009803d0c46022c0c283cf0a2a0aa46674185891e0f3c04580130c4600f40bb851505522924667804f12a225020bbc3cd091a145450e83c3007a004c4a5817723963bf46728cce82ef15743308397199e4bd406bc79f005901264dd870c8043299c628842118a5004e01e8049020e0f0c28a8a1d0026008406b8a908027004c2ac80618e021152010c049079a182c009803d0ab20f3c02783c3257e004401080610bf61044313874d1721018608381c91d56293c03080c9021a00047d58369030901867f68f5f1fea3fac7fc853d1a9e462c6ab40218ab200f495f80110786013c1e783cd042e33bc0248107296e120ca6288330a5e05dca8786c516360084030810d1fda3fd40c38fea8027012408380150ab2004c4ac87530d5a07dc33e85da802706ec2ac85e712b617943a583951dfe4afc28a801316c106ee3a983cd239609aa0a8cc17181e30340a88bfe82ef17045c88eab07e6134caad41518d662b2a024c0490ab2179c8fb93ed1d3e17941b485310116296406d85591dfe4afc53e8515002611bc38d87050e02085431b40498a2a05442ac92bf009253720a8c095149105061b480c10bcd04f6382881282730cf434d8afb0ca2) (ReplayFast.packedGroup 6 0x16642d3803d078e1ab42a8858300ee03fc1b480010cc60b04001814b030e120c3fb812d19ba323c20f874702d60a6c1f38cd3035e131c59e412d802a0cf464381dd191a501c14d83e70e7e30ac64485f106c2131c1198c6e80ef005403085990b4e00f41e386ad0aa2123c54b825702f201dc1608d0f07d6043e0ac8c9680c300f4356810f027e0534096815502be24540308c2882bf0d9c0874155812e0d9c614412d821e1ab42a8812d012a0552096c10f07a60f343568015098204b40af80b510920c144de83bc82bf1ab42a8815584a6507c2ba81e4825b053409f803d0d5a19342c18155025a018454b4155851e2eb45a78bc6829b04fc356848f02a904fe381810f821e0f4c1e686ad0aa2090433687290eb20ebc213410f807a043c096c095022a2452087c03d199e1ab42a8941f007a0f1c67240fb8816000a039c5770b4e2e841d6807281a719d419d869e80cf0efc40340518e121c4430c40278d821afc2cb89f0800700f4001802713fe12340338003007a009c4ff8cc100a20942033c003007a009c1c389fe80a3000c01e802713fe29f465f8483197205b411786730e7e32143ff833d1016068c3d088bb0752065c35180790b06083c4a0402780ce00f40288c85004e0f8a033c003007a28242fd8051190a32f43a48a7d046a06ec5de85a7008a4c0c10b874d19864e0c40788792582009c25e804912da32e44ec93db091611145808a0080a322f43ad8044804f2ef42d380270fb63302013c37d177a169c001803d0d1e009c19e883b01fe05ec04d848f14d604b465e8a0924be17ec0248b770c41009e0018a7d046a06ec5de85a7007a381440587f10db203fc04d812d04ea50cc6268b9701b648ba001c003012a00f4013821f0396327c03340278006025465f8c0d00a200045de803d026e326400381f3190a4c4440688a3004e17c404c954f0b06083c1db80678906403a001c095197e30340288001177a00f409b8c99000e07cc642931110121f5c40588bb012e03fc0018cc1067a030c39f8107197231249ce81a30c2649ac1674051826e0264606823d01ed000e04a803d091a403c0288099000608f407c8bbd286232142d4809701fe025465f89db02ee0f5424483a9077632e40698657189a0cdc5b5934680a32ef4a188c85012a123465e85a9197e02640009311101621740bb83d509120ea492f8cb9268e31342908048808b025450485fb03b2189a002c0670f3a0014231803f0ace098c862810f029a049422c825d0f8a01140288d69061e419a028c3d300a63484191846b11b600fc6b483990cca412c8328e0123ad011609280fb0c7a34843bb804508ee04fc0288d6920d1014625384a900ae069c2b2815f148a146c028413f89160cfa07dcd6911b6419a033c79d000a00fc2b38263029a002c22c878104d21e043e2803f0f3a159c12e800508b205340058125021e098c23190c504f618f4690830f08ee09ac07d813f0c160f140b1806684f700fc0428fb084d735a41354263860a1e74002830108c6418c3e28d68821f00fc3ce814d0016001423185670f8a050c1cc8d69021e09ec862840b08c6112c2358475060221b4840826320f109ee18787c51ad209ec3ce800508b200fc2b3830520cd09ee08787c51ad200fc3ce814d024a002c2b38d21064611ac182906b20ca14fc131426b807e02147c08f7d0a7e3484191846b04c63dda134c0851f5d098e2b583b50ec6205467d410f8f8a35a401f879d029a0494005800508b2118c2b38781010a0f4c087826304d20c247d74269853216a42d08d21291a122c0ea836906ce0c243748fac821f16a42d08f851efa3dcca468271021d098e18090c484bb117c002425b8b4e008c2f34251891e03fa126ccc914fe108466341b5985e30c42108a62834708c425a8e04833b0f647d34139891e04e207dc55109e60902030c48f079a00f4128824d00c24b2c31e80fa80c3124c247803d04a2093428f852d012e00541e383cd07a606740d181b504b6018412b91eb0e3a003c20b80fd02b1096e01185e8836b147c2968527012e00540bc81b508a1095e91385ab0b4e28d49fb83390041093624583cd049a4044188845084a3025c4ff85a7177909361e38097002a0f341e992cb0aa225fc68740618316057403090c9218e3e6486a894107fd091e0d686b9094908562b6856b213d04de04a8959049a0254192825113e2256c2f387050e96557c10a85c11782467428e84410f0e204c04c85d106d23b8c4218137061a14541234137812e0254154813725ea4344aa983d0842b02542f38369013202542f391f7064a094412687870a9a156c08e895b042a35f45b04251812a179c771895b0e0a204c04b8495049a0bcc1b486f10b6e1a2c23b826311e612cc42190d0849b13d45ec4247848e403c46a42418d5a0ff4129422ba3ea4a02113c6b906fd087e7728c0c83a306bc0e84215812e5402100c77327860b520c8c4210322080449042119fa63fe42318fe88127445c0499026841f013c1ea420d891e322a0ffc525086907f68d8812906320ab20fcc12906320a4a0fad0e32036439c84589a7217505e628f81f4811b05e404641e18a7a0b4a020c041095507662d38114838f089c11540f38aaa03ca022c2190089003e00d800e832b0c34187902a82c7005404b891c815f1234057415b898a)) (q (ReplayFast.packedGroup 6 0x4354309839a8087063c63e4039a1863f9416390a080570c44558401d802e188a00dc017267100662f380178026005c00e8095003600642cd855b07aa014c015809b0282169200cc01706d24e342ed8c6d012a00544b38f430a0624c400c85a707a622ac03982230e3e29ac34581410b3e125200cc03d0032006c0098017003a0254a5b83d500a62824015809b02821a9a00dc01706d2176c2ab85030399005e04a801d00361c74392861b0bee17f400b838700260f54029802b0a2600e4297855b008500e65178002802f004c00d861b002e00741ea8053013600e200bc095002a19f400b4039812a00f400e801b0c360f54015871d008a125401c85db0e02102c35292ca8073025401e801d0036186c1ea802b0e3a011400a8b4712c2304200dc03d00364d343a68095003224c49ca81c90b4e073427280491a51006e00c803d012a006ca5b8914803701c49c685db0072153c30e83cd194622ac48c84d70522006c007815f177a03ec22883b1091e1392038c74d0046189a01cc09501b60054109820b00721d340388627269a164c45588f10c5501c6105874d23d6006410c801d012a186c2fe872f2a2201c4009805280e3177c00e8095002a4afc1ea802b0136099406040398416025400e85db00721c74392861b0bfa140c8f5855b0ab2155c1ea80530056010e61e8b7880734e342ed801913c2082c1098095007a007400a89310072010c3ac8387091e120c9bc9179002607342718bbd185210943534043812a0cba01cc03d003224c44f082190426025406d801d0c16169ca909395042e33bc0e4833309ca12e426190d11fe643ac87a8339019e0fe46258fa5002654bc01c4019803a17ec6c581d90c4e1d3400c40398072443c87589df21c1007601e816b271a01c41e483c3016a01d42a983c7020213941b284bd0bb627444b0929308f654344f4809514121a742058043003a25045d3410182d6176c038938d07920f0c05a807513a225842a989e9012a00f42288a0880e30f240b583c3016a04040ba871b078602d41dc83b7078e05ac04a801516e20aa47a185e900e207fca59826d1159040600c810082eb0f1c919416b812a00542ef874d0bba0f0c0b585fb079202d403a8881126e0dda0b5c3c302d60f2405a416b8bba1d342ef8095002a01d444092930b5e11ec2fe85730d125422029c05307a9030604a860b159e05ac0608643172905ae86490d313be431a0b3c16702d21db20b1c675049d057e38d84770b7d05660ea844b27de490a0aac00f055105368148f672a2e406a09fcb8b0ba62f8a087c097021e10da096d1151f52426412190e4821f025c41785d30cbd03be3a380ef180d03f605193c1056503c69d482730c09036604c802a81af026414f407781ce2482030c23504722972012d093201500860f3900c801f0f4c1e386ad007a018412d800f0042009403b809701fe169c2a88a930d2600b439585ff2882525434440258042003c04b806107a60f1c356855109064cf41c38a93004a0bdc3364025812e000c07f864d10260da43a78945039612f43768001005a08840e3814b0cde00941b6833d02d6332c6198cd301e205b40d78351051500966478c8729f63222010c00f012e03fc03085a70d5a154432685830042120c99e800301b2035c4098369128a12f400081c7029600945a78a7908cd035e001809701fe19b407e8cdd191e30cc11885f1023643ca010c00f00c2096c01e83d3004201de124920901ee1a72010c00f012e01842d3803d078e1ab42a8864d0b060a3c0108c8f191654744e486a1005a035c45f863d0c7e21e427f94eb097a322c49f860305d500860078097051e01842d3803d078e1ab42a8864d0b062d3c66e84a313de00b406b85ed0c7a18fc87994eb0235003e03085a7007a1ab4326858300ee003c010810f27ee1a8446088110e2a4c8c8b38a82821f120c24783690332000c00081e9029600945a78c8d1ea2321a012ccdd199600946474021801e01dc03085a7007a0f1c35685510c9a160c5a280210906123c0cc80030cda03f466e8ccb19c22a1c647841f07ea53340b5880b100e0004a0387dd06be30cc63c80e70be2089c16b83e51abe19e410140fd8c9a1a8445f88610f463834643816d0ce60a2c8ec8c8900021354301402180c2169c0078b4500ee00f4356864d0b064fdc35088c1102200841c18714804301842d3803d078e2a5ca0381b506e619342c180770d5a4fdc35088b70fde22fc43083f7001e1d7c5a2801507a615440c5848b000619b42ea824d02f217b43398f9900420d8c0ba8943268e0c84a198433292e20ac3f687811b460c74043400f80ee005403085a7007a0f1c35680d9152e003c356806100ee0d9c2d3803d0aa2160c1b2864d01b24fdc35088bf0f4621e400089e701fe000c3948495171a052c41683e081b3123c0cc800306ca0c44000814b203101de03b836700ee0e1c06c80ff0aa21ab4a4680610b4e00f41e393f7067600846c1849481b301dc00a80610b4e00f41e3848f152e003e963871d082e003c07e810e80ef01842cc85a7007a0f1c35685510b0601dc096848f1be2036412b412d968a523432680ff1526360c3368df10c7223646348275025a0cf46438a73191a30ac33980e70d362154364412d99ba33845438c8f1866039c36487dd100e15e203bc01500c2) (q (ReplayFast.packedGroup 6 0xc3421194e91b6225547fb40698926015c24480e30cce04f4205922300d104f6333874b0d620da4225815f0f4e35f428a821080d3199c20583c3026e11cc034845b1fe1038e333874b0e0e04f407140ef8136240a00bc60b01dd001e00b800683cb005c5ef415f8e56057a0b7c01702dd077e00b8e9e83b7005c9f641d9802e187a047c209011d075e24681168347120c08b400d80fa0032050c5430141056e39b815a8327017c758416386e2058a0abc22d045204020a0c4211b2224ca020c14109ee01040f24133984a2fe456687390dc904663808118825710846ca411d9fb6417c829897b20a9045e08b80188233005c2f04117822e0da40138705023204ac00184cd25123fcc064836700e904663828369004e005c4ad811703323fcc42186c30232124c245919d16e647940c981e882330da4013811703323f9c1b38647166e008c2904117802e072c01e4115802e46fa05ac1db204d02761b980e7058501ce04e811703460472025c1d90039001e1e983cd016a01cc00389bd0095001e0f885a7022a04cc2d1803d0232120c00341198b46169c08c849480e7169c1e983cd016a164c0f880730eb20ec48e7829080e7169c03940078cfe001c14341338b4e0e1c039c11503d9012e02585770b4e077c0eb807302ae10e4288813283e3169c08a848f03db061c01e41db83b600f20f4d26119f9010611a8094804307b4020802083cf0da40134161a596000a003c00702c101ae003806a80c3001c030416f800e2852055c00702dd005600a80aa83cb001c17241dd800e283a0eac007064d074e0038e9c839b001c53441cb800e0e420e4c0070b1101be003806e836b001c51a41af800e07720ccc007137d065e00389c08313001c0e44187800e24520c0c00711d505e60038a9082ef001c54b4175800e333a0b5c0150cf5050600381f0827b00542ca4137800e38c209ac00727ed04b60038a328243001c473411d800e293208bc007148d043e0038a5a820f001c5304101800e297207dc00714ad03e60038a5e81ef001c52940f1800e29ba075c00714a903760038a7081b7005429b40d7800e28da067c007153903060038a76814f001c541409d800e289204cc0071461025e0038a50812b001c5204091800e2a12045c00714e9021e0038a6c80eb001c539406d800e2962029c0071501009e00380da802b0054003c0910116025c0138053010e026404a8107023a538415480d70502001c07c8c57119201b44269409001e013c2ec8b511c9e38ac59f805f20a901b604c806d010d001e0488087000e16a403a4091800e00f404c82491dc60064a4a93a901ee0fec34e408b804e021c04c808b049203c2045c097004e014c043809905462a4a029c0530a2a026404382a9079a014e09b808700a6545414c90c70132422486a80fb1f31014e04c8053010f021c003808b049200045e18bad2512000a045c007007a026404a933725e9021e0438007007a025407c92f4810f08f40c0406d8b52014e01382a8800f326404c805304960484003848d070e025c241815080d31c0c7fc4065863201942c64059803a2f12026c14b025501168718a03211500b680990271406405a013c099023a01b418786cf061a0c0401390192172435c31780eb009e431a013c137010e026408e830f00da3b8c186830100b200b40268369012e041c013922312924bdc08b80450259009e09b808701320474187806d1dc601a49d4949503a6092c1868301039601641b0804d06d2096413782a719e2009a02cc09900b20472016c1370132047403493a9292a074c125806d061e021c186830106c200b402cc21b079a033c08080452052430c17189a521c9011608080990a86011480d901302823d9a022c099020e01147cd908b03fa42ea022c1010a8602640b5814102e900b604c811d008a47f4235804d020e0964153802d2032434c86b8f9900b200c428b90c707864322016c1cb1dc60da404c811d007a025c04a802727c2122409a4027807a025c04a94b31eaa00b40138134808b026408e8ee3007a025c28e855504de15843938e17051a011455688d6808b1a9c0224027804e173c0c4408780da026408e949506d2013418081cb105a0cb410d92f7068e4a4c04c820e80db026408e81370182022c1878069013252542368343013a0c34180813d0242092c9d4804d020e09640bb809104de021c0368689014e3252043d0291f52430c88c82e3025233e4a2c808680db00f404c8097012a3074087806d0dd21d544db819d22d2184c2e99027222e27f4018928928fd01b660e8099275200f408389f106ae05e458a80dd262e0f0c261902500da43ac7d286ff221d05e604c848925ee045a048c099292a025c04a8bc5012221048e98bc70306174c2014091807a025c04a828d01220ca20bbc099292a025c04a8107054e0cb424c922312122afc4a485d3025904f604c821b079a040409e854902d605047b38175893a3e5a0b5d013093a421a0a0c10700ba03ec62d8f0a827b026408390bb1f36422c80d812919f251648d84101813244647d5909b21ce03ee083885880b3118c86a90b900b23e62045c08b060204dc187830d019f406486a86a70132435c85c8f9900b2431a060c137013209241ae8c9880eb1af401e40718c2633d2029c095027a179a024d2d31189011686390d32112) (ReplayFast.packedGroup 6 0xf40098369004e041407f805321660d8413e405386d2009c000803d020a00541b380bd0e060d84186830104fa00e46858775193a052402682888067134c019800301fe0da4000814b019e009c0098703061a01ac10882ab01920d9c1b0806f00ea021c56d80528067004c1b48027000603fc000814b007a42cc55886f308460d8415c82bf04fa1804292852d006602bc17382810221033e1b480270026145455880c3a94e0612009c11900261c140b0802381b2008c039406780ce4c2a05ac0cf0d9102c606189a1023901ce0b780730552045c2478387003202c45da8fe6816300641b481d480e704540398013232a0aa4153811707aa462408b801903ca076c3a785c1095d01ce2ad801300e60f540d181df0b0101ce01e82a70272488c03992bd0a6a074c00a80b1033a02d4309818f21c6425c049943e80e70a9c9118139007a01cc00a861321c6151409e4073854e488c08b8387029e0f541d481d70346123c5e3818100e5053e08b8387054e00f491781d7091e30a209ecfa71fea2bfc84b413b963a1212003c00713b904e60038bc48237001c08d4135800e305208fc007023d02ae00380aa825b001c0ee40f3800e03ca091c007039104460038178821b001c2954105800e05da07ec00702e902a600381228123001c09a4085800e04b2037c00701210196309801480b315142214055861a074c0118015007a0f1c1e6801b1ee2414c7ed9055021a5462025c03d1fb6414c00a905503420e4c82b402380460062021c03d04c2016430981048067001c0378b2b02f1006e0dd80151c9e074c7f48f9b001200f200ac01520c2006c7d483cf1a49006e00d8015861a005200dc03321aa006c0c1906100963492019c01b008641840a78033222a015487781c50e2d015683083c31a49012e95d80148087074c00a401b879a160c1e3801b21dd00560259029002a3ea486a818f0062015487280a9103e1e04042800b00860c3c88c405580aa0f3488a405580aa40a400a8fa9031e00c41e190ef1dea1e0444981e1106a4462025d029002a3ea486a818f20c2019488a883d0c7643bc1e1801500963ea2032c0151f5240a40c7800f2232511402f83c721dd005600a83cf00c9005681483cf01360f4c24990d5222a2f1c0c180a9002a207c83087c51079005600a83cf21c90056003902901360c248618129008e157c0c580fd037a116488583c90916123c31e803d1e0a005497a40fd87322e8c68883d32229019602b8d3321ca40a41e991151a2203f488c829721aa42641e490ef00ca1f2c40e80a880cb019418490c281fb46bc40f88170f8a1d9c07e80571346418414b90d511ba426207ec18b134a430c7dd8271221502a68729029007e46bc88c800f222a34441cf404b8f86207459790e4803b070c013401ba22a017c8728079001e44642a484431c56435417181d30389001e00d804b007a001c1c38186800f06ec07e80a9003a003c00386a7000502a600d80a9185103f6025803d0036123c0c340f182da091a072c20d15cd030630980598552016205ecbad00920da400080e5190e03c407e816d0182218c3d2818b038e01d405e800323b22a4c5c28c2b013a06b409c40bd80920da400080c110be17ac05e81c700ea320c0d780e9022203245ff40c181e2323c0728c8701fa03040248673269610b409d81bf19120a2c001413b8006081c0728c8701fa03c464780c100921d3c339828b1912134c28540bd81fa01240728c8701e2323c33980c10b4e53146778003078a04ec9a5828b085a322436280bd037d04ee060807517fe01243a7934f1856039c1b4800110b6217c3fd87e1036604e61b08c6e81fb094406040498272000407e85a7018253146418759269e30ac0788c8f19220394643848f03b2085c07f8bff0bee05b44968c6f027607040018b2909a24d240a5943b187e10b4024823e8277000403a8c89163e074209cc0c101fa1d649a78c2b0b4e531464185f3192203c464780e5190e04e4546800302b6322207ec13b01fa000407880e5191e324439b8c870ce604f4648835f17fe31bc29586b907ca3c8209ec0c1027213e41068c8d01e2323c0728c870bde17c46418c2b280e0ea40fb8404827703c459440fd81e2030400c80031652123c07f814b038601d45ff80270a56032480483111fb103c624680c081cb120c060c0751916030401e407d8be2039c1b9823722c204ac50983df152a0504438887d00f601f43ee92210ee616d405180e501c706c4071893481cb0fc41a08db902ce1f2a071c0e701c5033e02e80ce81c706b40d58200819f16d4051802f010a1d943bc87cf10fe0bbc15a40c195ba012c0da4095899e486443988af0f5221c43fc887d08421cec1b79451286a06b497c86b923b60314371862f036e027404a83408133072c025869c812b039407e408b8332304a035cd190eea118c64e4069807a02a40e5836106d20d9c249811700d2000c07184bd00d6030492f80ce80d701ac0458095013203c4988814b281d01ae92f807480d3000c1b48001022e122407184930cce032403486a90b3a0f342d4806b0816084422591fd0f4d01ae1b08369061a108ca74813b216501a606486672396045c24480e306d2124c034815f027a102c50e83c30ac201541d384111eba01ac7e9415f861a108ca748a1d135501a61b4849300d2)))) (q (q (ReplayFast.packedGroup 6 0xbb43e987d10f3622740a98659003f007c8be4025a43221cc3d48237012a0524940401f8cea0dc490c8873115e21d445d87f10f4221c43a2833b119e349c93b80d31e9e18bc09485871ba61f2444e87e90cb60bd40989450803b1dcc02e80a3005e038a00dc8b7118e197430986de802744bc81b81931f7100462478001091a120c1b381508017000409a4005807a00140008098800b120c246800501360004003c38702a1001601e827f01f900060038013003200040278001026e001c0008003188a0014005801108be393c82e40119c9e402a005c015001600f400088310166000c0038c452596003c00281b90026414c8718613043a422c90f80631be2010c15f835f1699002e00380010006311400a8005003626bc22f8b508003001c00980052166004400e87830002003c05b8219041637c4182806b057e0cb4150835911ad00060028007002a270c0dd80030002002a00ec003003e007400381bb002a00061e98000803f001400381bb16120044859801500260c44558800308b2117c6f886bb009a02ec164905b0c7a023c1ba80d10a0e139200ec005000e000c00589c306222ac400786550f060aa40c78ab68017001400381bb002a193404280550001001e00e800b000a000c003801f138606ec042401f800a00740038015001e36c401e801f0c26026c09c401f818200f200ec003003a013c0058027026e0da41a992ca803b001c002804f16a2002c00a801b026e000c22f89ae80370014012400b83a6001c0d28055000a069400d8fdb02ba066c0ea4005861a0c3c0dd80052032435c863800b060242e400e8844801700140dd90c71fce0c3c00290d7203246bc40a87e71cba002c00983012172211470781c306860dac1c38117002a0b1c050400b861e06ec00380150316001480c90d7218e150c4d290b904e207ea003c48f022d00160028117091e00ca002c015000a0c3c027800713ea00f400581a7033e10e45df8c010005002e03c8301067e002c00f802d08c600ac01f8028803f065401f801e80571274016400ba1ce011485d4007800a013c003831f000e00141878301002a00ac09b800a8057014c7b3400b831e00d48159017132a4092003c00506020c3c027800b002a001c87390bb1f36150c018802b2596438436e8680805704dc0024007800a0c04027800b002a0c3c00381372595002e18780151ece406c8159017006a18bc06a81372049001e2a28ba3001604a42218f96800b00141e68005001e001c0258acf00720c040154039802203cc00a803b060200e201dc0f3078e2ba40c780588073063c7f490bb211607e402e87790f2a01fc0648566800b001c0258011002a0c3c01d8185183a0014567809300020844180802b0072439c34b848f012200f201cc06f073d00ae0298f9a800f001c02589f5008e00ac04d80de800f012c28e85550ac2015c015809b034e067c1e4848f007a00e400380ac80af012c2aa803b0abe158429c8011000a024c108805721ce3eac67d806f903e01bc76240578d2e09bc5e3404b80060044025805701e60c347b3901300ba3d9c17d83cd0299015e187830d002a0614000818b183a012c80d8f6705f63b12025c011002a27d41e7830f0792000401e81a5091e1dd42808074800b012c002830100a500160a1803b009600540c288a1000a3fd417c8ff8800b344c40f800501920202029cf97093a3eaa025c015183a06145848f9b21c63fa4873802f06021a5c85d946311620c343cd901b031e266a01dc18b031e06ec0158f9b06023e5c24e830f1f5500ae0dd8acf002a0c3c02b8297000200f418081f5003e1274014c2f92181007e88b807121350046008830f0022007c35592cf070e199c007801500520aa409c85d3027e025c5ed8b2d05fa4c0200fc0150022003c00f94230f06199c1888ab100521954154818f0272174c3098ac3092234f2014c011002a519c5849467001e1a3c1e480b10099007e18780118022124c0094011892602a434785150022439c86b8ff9007606540298fab13ea0f2419f9117042a1832008c0a9002a0044052830d2036431c4fa8f9b031e00ac553803c80230054052800308ba012c4fa848d0b52122402a9203005200e400882dd003e1392025c04b259502a64e180a9060606ec04280028153005418a84930376021c052c0010005021e1e9805480eb02fc0c4406b85b202b2026c30f037626aa025c5d1061a1aea000c04d183a174403a8001159e4b2c205806b0422214c07f8085060200b423181471f3642ec86d833f079218bc2d980a52116089486c402d9ece0cfc0169018800301342e88013061a14cc58480010792393c0254075809a01d40098079061a00062e88b09003611747ed86bb015607ac0004075809a30742e880132596102c035821110a601d407f40859562118c584407581562b3c03a901b203e234c052881f0f120bec065407588c6063c863404d9ff2174402689c280df0324002404da1ce004c05580ff0002435c186836501ea043492f833d0152123408d403380260062015c0d70ba60212009c02b0a2a0da401383610066004c8598ab1007a09f4096804d000500ce061802b8066004c0f3806f0d762c24001845d08be00ac4e1406f861a00cc001830f259500e618783010071014e0c780fe80731dd401c8d191a16127464e40338066) (ReplayFast.packedGroup 6 0x133c0068ac5004e2b1a006c0010016133c00f8be712d625a40124003802200041b38c1900220004005800f005a09bc8f6820b061e0d643ab83651666055c1b380050832010c244809900062f4c8e5816b0b5a005c0208013055648ec0248045120a0494015814b032a02e4329864f17f22fd44b8896f17ee3c5c0c885ef01d210241d5800d0f7100ae0008acd23b62b1a00bc001001e005c01640218fe6013c0298bf0803b0004008800b06ca2ccc1b38359159a2b1c562801b0842133c013400f803a003c019401d80022e1c004c00500462cfc50e800880330004005898d131e2fec611802515a1005e0088365166601a400d800302962f4c09a8099002e51bc01a887504aa215c03e8389071e119200bc01106ca2f4c0018011184a261c599814b02ae04d41ac819502fe2fe409986d1003900460168021091e0044000802103160f1c00b801900790046010809b0552123c0c28023022e000409a830f0022024c032803c80430084017802a80631a7401e402b8046406400783cd000204d401590d7218e1a9c0028299078e3e642a4908921922ba45bf91af0ae220543b183b3083e00f2017c001109a010c010c00505520c3c0008135000a000c01d803e8033012c34e40098062002401580210032288c0174033806600b2014c0290059006e168801a802f0b4400b4045882a011202cc3170089015e4a7804480ab4f94022405393120112026ce2f0089012ea03804480930adc02240418506011201bc28500890026004905280630024805402f80123dc2015c00920a1008600490628033002482a4013a3220112008c12317910026016802304c200140048155062900260dd8023060a00240b7802d04c2001401085d90002099c3e1881d0022485c00a401184c2001401085d90002099c3e1877f167e000400282611532406c7cd878521b100267278009022e004400c4009805e0f1c01e800104c2176409787c30efe00140158009002500be0028261055200b2004c0091ff63f5c3c29000805700147cd401d81ce17c41b98739003a044c3c5878d0fba1fe41f28341115e0b5c0b4802a803b039c2f883730e7201ec00e87e31002233404182d700574714081401d8f5608140c69280802f00045c38493003a002c0008017013600bc00883691666011401b802b009e03ec944810e80570114000800b00220da45998031008204046018c2301ce0124025802b0cde1c3c1b0817f00ce2fe2015c0010022308c60181010016005c08b8369008a1a6c032802b0f22022c6a6404b802201044608811023d01262bd80111836026c3268697007e008c1e6840b0916112c0448158807f0aa40c2830d012500c600b848b004600c40808c031846306c60f86731b92097c3268583030a1a9a018c04f006203ea01bc03701ce005c0278c03184613a45f6831b0cea4edc12f403781f604040cb803189b2043a017c01d00160004022802d013600bc247815d092608ec9e5803101f60404083819713e6043a018cb17009e03942748061087630946118bed183619444b1402f803a0004016800b008a00bc60481070e8e123c5e98c250842486443c802a805f0074016804900022ccc022800b005a000c2478d2b100e1f7404d85f109264a240808c230ee64edc025401d803a00b60008b86803b006c77b80fe803703fc34a800b06b201142f8848b04a20dcc0188745003600740008c211322309c4c981070ce6039c11b842128de050401a812b10e20abc01781ef005a0d240b88340803b2ff450980dc8037011412880310e8a17c42458373003600044b78bf712e203ac5fd946f01ce08dc21081410ce621c41ef81ef0daa013200dc0450002014c04d848b006e2ccc08586b90e8a17c400e8237007e03dc087805502c619441f28879003613ea00eca6b02ca1d142f8840110e221f43ee83e500aa039c0a0803500ee027412a82b112ee007202ac1cd01f100de3a2809b035a133c1168373173a027c438887310fa1fe43d4943526f6073c0a18129006e356c0b28341013a03b409080cc80a7026c122817b279629ac0a1800116662f4c5ce822d045500c62f8809b091600c40bd8a6b00022f4c60d8c2518462fe460f86510e7213b2018c48b006200045fc403180a6029c02a8bed18ce3184018405581ce1ae439c85f106e600046118983130e307c630816307962184402883f0fc21b249108c1b04f209dc158865107da4d1c4a182af081a161c218891b083e4e12029c0011849013e210892f0055013607385f124323efc03b88710a7616143ee87f9016a4882025c7471a5619444058809117622bc34d870f02e500e6266823706de06b46a19279018a031c01c404781c225fc03c812a808b00045f240438b52123407e803c80470c340028023010e0aa409c803b807600f2011c005010e008c0c281d31fea2ecc00a803d21c6074c7fa80051f4e00042a2813a807f308c11b80f88077160c0398064800f00042468483091e001a01cc109068206340938984804b06b439c8421099e009201ac86728dd00ce00282a8806317c41b987390d72078c9f1401384c217647278013224500b63b2805b00be4e8a012c025028a1e4a015c5f10fc6229c3b9861904ea160c014c005054d009e90c8873115e1ea443887f9046e1d1435c92f928a24a048ed9435238a48b406381290566)) (q (ReplayFast.packedGroup 3 0x9bc02b80590352004c01b817d0556012406d864b085a003c2108d1523b621d45f389ed17ed003e0008bf917da307c401937a801300140aa8008801b00440018ef70316006a001c02d00160044000800306ce00346128ad3184e1d142108020801b00440008003001e0d94599836706b20c041878019002e014c00f800d159a00744918ac6803f0004079805500610036008800b00020d9459980030032008c002802904ea007c2108d1522fa00344388be712d625a401c8928803f00045f693491835005e008800b00021ce4599815706e6039c2f8801b009e2fe40bf86b907d22fb44168c1f0ce603c2006c0010016) (q (ReplayFast.packedGroup 2 0x1b40008b870022002c000800306ca2ccc1ac92c70e3a1c6c08b80151dee1a54006804d0046001461289931322309c5fe8bf10842011ca3781ad002621c443b82ab0ff2228c1a5834f05da16c444a8050800b0044005800100064b1c38d800d009a0d9459983590e3a0914011808d001200140778301061e) (ReplayFast.packedGroup 0 0x70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32790 : (runProg 6 (evenMask 217) (s32790,get4 s32790 0) p32790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h86 h88 h90 h92 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z6992,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1989,(R (R Z5366 u86 86) u106 106),Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R Z6206 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z163 u36 36),Z3767,Z7291,(R Z163 u36 36)⟩,⟨Z948,(R (R Z4871 u38 38) u102 102),Z948,Z948⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R (R Z6386 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5032,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2478,Z5854,Z2478,Z2478⟩,⟨(R u94 Z3221 94),Z6590,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4296 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5195 u20 20) u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),Z6063,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,Z6761,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,(R Z5407 u86 86),Z2050,Z2050⟩,⟨(R Z2907 u88 88),(R (R Z6240 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R (R Z7398 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4905 u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2318,Z5747,Z2318,Z2318⟩,⟨(R Z3095 u44 44),Z6420,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4120,(R Z7648 u92 92),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2528 113),Z5958,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),Z6624,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z602,Z4352,Z602,Z602⟩,⟨(R Z1736 u36 36),(R Z5244 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2689 100),Z6108,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3434,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7154 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z788 79),Z4764,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2109,Z5600,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z3864,(R (R Z7498 u24 24) u88 88),Z244⟩,⟨Z1075,(R Z4935 u20 20),Z1075,Z1075⟩,⟨Z2351,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z6470 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R Z4202 u20 20),Z7765,Z455⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5118 u38 38) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2545 49),Z5992,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3270 63),Z6672,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R Z6144 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,(R Z6865 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R (R Z7213 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z864,(R Z4798 u86 86),Z864,Z864⟩,⟨Z2155,Z5639,Z2155,Z2155⟩,⟨(R u90 Z2995 90),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z300,Z3980,(R (R Z7527 u24 24) u88 88),Z300⟩,⟨(R Z1176 u88 88),Z4998,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2398 u102 102),(R (R Z5816 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3199 u30 30),Z6558,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4244 u20 20),(R Z7832 u104 104),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5160 u38 38) u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2577 113),Z6022,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,(R Z6719 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4600 u38 38) u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1893 u38 38),(R Z5308 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z6177 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3540,(R Z6920 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7036,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R Z4660 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,(R Z5372 u86 86),Z2002,Z2002⟩,⟨Z2855,Z6212,Z2855,Z2855⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3774,(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z167 u20 20) u36 36)⟩,⟨Z952,(R (R Z4875 u38 38) u102 102),Z952,Z952⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5720 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6391 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,Z4048,(R (R Z7554 u24 24) u88 88),Z354⟩,⟨(R u90 Z1323 90),(R Z5039 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2499 108),Z5864,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3232 63),Z6596,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R Z4300 u86 86),Z562,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5201 u20 20) u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z6070,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3380,(R Z6767 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z7093 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4738,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2055 u36 36),Z5449,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6260,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R (R Z7403 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z4912 u38 38) u102 102),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2328,Z5752,Z2328,Z2328⟩,⟨(R u108 Z3105 108),Z6428,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4144,(R (R Z7670 u92 92) u104 104),(R u1 Z414 1)⟩,⟨Z1383,(R Z5070 u20 20),Z1383,Z1383⟩,⟨(R u113 Z2532 113),Z5964,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6640 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4424,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1765,(R Z5250 u20 20),Z1765,Z1765⟩,⟨(R u100 Z2693 100),Z6118,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3452,(R (R Z6804 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R (R Z7174 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4775 u20 20) u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2131 u106 106),Z5607,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,Z3874,(R (R (R Z7503 u24 24) u88 88) u92 92),Z261⟩,⟨Z1095,(R Z4941 u86 86),Z1095,Z1095⟩,⟨Z2358,(R (R Z5804 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6487 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,(R Z4212 u20 20),(R Z7781 u104 104),Z470⟩,⟨Z1467,(R (R Z5129 u38 38) u102 102),Z1467,Z1467⟩,⟨(R u49 Z2549 49),Z5998,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3274 63),Z6695,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z686,(R (R Z4518 u38 38) u102 102),Z686,Z686⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2743 113),Z6154,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,Z7223,(R u65 Z116 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4832,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2160 u44 44),Z5649,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u90 Z3006 90),(R (R Z6366 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3988 u86 86),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u15 Z309 15)⟩,⟨Z1181,Z5009,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5821 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),Z6568,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4261 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5164 u38 38) u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2596 49),Z6030,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩,⟨⟨Z715,(R (R Z4608 u38 38) u102 102),Z715,Z715⟩,⟨Z1912,(R Z5341 u86 86),Z1912,Z1912⟩,⟨(R (R Z2804 u86 86) u102 102),Z6182,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3559,(R (R Z6949 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7049,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4684,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,Z6222,Z2870,Z2870⟩⟩,⟨⟨(R u100 Z180 100),Z3799,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u100 Z180 100)⟩,⟨Z966,Z4879,Z966,Z966⟩,⟨(R u108 Z2287 108),(R (R Z5724 u38 38) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3073,(R (R Z6398 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z377 u24 24),Z4064,(R (R Z7562 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5047,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2514 49),Z5914,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z6607,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4309 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5215 u20 20) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2678,Z6087,Z2678,Z2678⟩,⟨Z3397,(R (R Z6779 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7117 u92 92),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4747,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2086,(R (R Z5478 u38 38) u102 102),Z2086,Z2086⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R (R Z7408 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1038,(R (R Z4921 u20 20) u86 86),Z1038,Z1038⟩,⟨Z2340,(R (R Z5792 u38 38) u102 102),Z2340,Z2340⟩,⟨(R Z3119 u92 92),Z6442,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u106 106),Z7740,(R u65 Z437 65)⟩,⟨(R Z1390 u92 92),(R Z5077 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2536 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),Z6658,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4440,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1787 u36 36),(R (R Z5261 u20 20) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2705 49),Z6132,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,Z6814,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4783 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2141,(R (R Z5621 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2977,Z6342,Z2977,Z2977⟩⟩,⟨⟨Z275,Z3880,(R (R (R Z7508 u24 24) u88 88) u92 92),Z275⟩,⟨Z1129,(R Z4950 u86 86),Z1129,Z1129⟩,⟨Z2367,(R (R Z5808 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3182,Z6536,Z3182,Z3182⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4226 u20 20) u106 106),(R Z7802 u104 104),(R Z482 u26 26)⟩,⟨(R u94 Z1478 94),Z5135,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2569 113),Z6007,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z6702,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4538,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1860 100),(R Z5290 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2753,Z6159,Z2753,Z2753⟩,⟨Z3522,Z6884,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7253,(R u65 Z127 65)⟩,⟨(R u90 Z910 90),Z4848,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2212 u44 44),(R (R Z5672 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),(R (R Z6372 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4006,(R (R Z7538 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R (R Z5023 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3212 94),(R Z6574 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4267 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6035,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R Z6750 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4616 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1920 u102 102),(R Z5351 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6194,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,(R (R Z6953 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R (R Z7083 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2029,Z2029⟩,⟨(R Z2884 u24 24),Z6228,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 Z186 100),Z3813,(R (R Z7318 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1000,Z4891,Z1000,Z1000⟩,⟨Z2300,(R Z5736 u106 106),Z2300,Z2300⟩,⟨Z3089,Z6412,Z3089,Z3089⟩⟩,⟨⟨(R Z400 u88 88),Z4092,(R (R Z7566 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z5054,Z1343,Z1343⟩,⟨(R u49 Z2524 49),Z5947,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z6618,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4336 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1712,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1712,Z1712⟩,⟨(R u100 Z2683 100),Z6098,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3417,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7136,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4757,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2099,(R Z5492 u106 106),Z2099,Z2099⟩,⟨(R u113 Z2940 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),(R Z4929 u20 20),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2345,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z6456 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R Z7752 u104 104),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5093 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨(R u63 Z3266 63),Z6667,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4460,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1797 100),(R Z5267 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2717 49),Z6138,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,Z6846,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2145,(R Z5634 u106 106),Z2145,Z2145⟩,⟨(R Z2989 u26 26),(R (R Z6350 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3884,(R (R Z7522 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,Z4983,Z1167,Z1167⟩,⟨Z2390,(R (R Z5812 u38 38) u102 102),Z2390,Z2390⟩,⟨Z3189,Z6547,Z3189,Z3189⟩⟩,⟨⟨(R u90 Z488 90),(R Z4236 u20 20),(R Z7819 u104 104),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5146,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2573 113),Z6015,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3298 127),Z6712,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1885,(R (R Z5296 u20 20) u106 106),Z1885,Z1885⟩,⟨(R Z2776 u38 38),Z6166,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3531,Z6899,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7264,Z141⟩,⟨Z935,Z4857,Z935,Z935⟩,⟨(R u108 Z2219 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R (R Z7544 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R (R Z5027 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2454,(R Z5843 u106 106),Z2454,Z2454⟩,⟨(R u94 Z3216 94),Z6580,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5184,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,Z6756,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R Z5359 u86 86),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z6200,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R (R Z6958 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z6997,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z4640,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1990,(R Z5369 u86 86),Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6208 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3769,Z7292,(R (R Z164 u20 20) u36 36)⟩,⟨Z949,(R (R Z4872 u38 38) u102 102),Z949,Z949⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6387 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4036,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5033,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2479 u44 44),Z5855,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3222 94),Z6591,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4297 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1629 u30 30),(R (R Z5196 u20 20) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2647,Z6066,Z2647,Z2647⟩,⟨Z3372,Z6762,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7089 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4733,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5413 u86 86),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6244,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R (R Z7399 u24 24) u88 88) u92 92),(R u1 Z200 1)⟩,⟨(R Z1019 u88 88),Z4908,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2319,Z5748,Z2319,Z2319⟩,⟨(R Z3096 u44 44),(R Z6422 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4124 u20 20),(R Z7650 u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨Z1366,(R Z5065 u20 20),Z1366,Z1366⟩,⟨(R u113 Z2529 113),Z5960,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z6628,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4356,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1737 u38 38),(R Z5245 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2690 100),Z6110,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3437,(R (R Z6800 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7159,(R u65 Z62 65)⟩,⟨(R u79 Z789 79),Z4765,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2121,(R Z5601 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2953 113),Z6314,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z3866,(R (R Z7499 u24 24) u88 88),Z247⟩,⟨Z1082,(R Z4936 u20 20),Z1082,Z1082⟩,⟨Z2352,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R Z6472 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R Z4204 u20 20),Z7766,Z459⟩,⟨Z1447,(R Z5120 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z5994,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3271 63),Z6690,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,Z4500,Z671,Z671⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2733 113),Z6146,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z6868 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R (R Z7214 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4804 u38 38) u102 102),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2156,Z5643,Z2156,Z2156⟩,⟨(R u90 Z2998 90),(R (R Z6362 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3984 u20 20),(R (R Z7528 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R (R Z5003 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5817 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3200 u30 30),Z6559,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4246 u20 20),Z7839,(R Z507 u106 106)⟩,⟨(R u94 Z1536 94),(R (R Z5161 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2593,Z6023,Z2593,Z2593⟩,⟨Z3318,Z6721,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4602 u38 38) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1894 u38 38),(R Z5309 u20 20),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),(R (R Z6178 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3542,(R (R Z6932 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R (R Z7039 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R Z4664 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2015,Z2015⟩,⟨Z2859,Z6218,Z2859,Z2859⟩⟩,⟨⟨(R u100 Z174 100),Z3793,(R (R Z7310 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z960,(R Z4876 u106 106),Z960,Z960⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5721 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,Z4052,(R (R Z7555 u24 24) u88 88),Z364⟩,⟨(R u90 Z1324 90),(R Z5040 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2504 u104 104),Z5865,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3233 63),Z6598,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z565,(R Z4304 u86 86),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5204 u20 20) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6071,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3392,Z6769,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R (R Z7094 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4740,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5455 u38 38) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z3842,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u1 Z212 1)⟩,⟨Z1023,(R Z4914 u106 106),Z1023,Z1023⟩,⟨Z2331,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2331,Z2331⟩,⟨(R u108 Z3109 108),Z6434,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4154 u38 38) u102 102),(R Z7677 u92 92),(R u1 Z415 1)⟩,⟨Z1387,(R Z5071 u20 20),Z1387,Z1387⟩,⟨(R u113 Z2533 113),Z5968,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6642 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4426,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1782,(R Z5257 u20 20),Z1782,Z1782⟩,⟨Z2695,Z6120,Z2695,Z2695⟩,⟨Z3456,(R (R Z6805 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,Z7175,(R u65 Z66 65)⟩,⟨(R u79 Z793 79),(R (R Z4777 u20 20) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2133 u106 106),(R (R Z5617 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,Z6334,Z2961,Z2961⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z269 u38 38)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R (R Z4943 u38 38) u86 86) u102 102),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2360,(R (R Z5805 u38 38) u102 102),Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R Z6490 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,(R (R (R Z4218 u20 20) u38 38) u102 102),Z7783,Z472⟩,⟨(R Z1468 u30 30),(R Z5131 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2550 49),Z5999,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3291 127),Z6696,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R (R Z4520 u38 38) u102 102),Z689,Z689⟩,⟨(R u100 Z1854 100),(R (R Z5285 u20 20) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),Z6155,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z6881,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7224,(R u65 Z117 65)⟩,⟨(R Z889 u26 26),Z4836,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R (R Z6367 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z315 15),Z3992,(R (R Z7535 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1235,Z5011,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5823,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6570,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),(R Z4263 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5166,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2597 49),Z6031,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z6742,Z3324,Z3324⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4610 u38 38) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1913,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1913,Z1913⟩,⟨(R (R Z2805 u86 86) u102 102),Z6184,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3560,(R (R Z6950 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7054 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4694,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2025 u104 104),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2871,Z6223,Z2871,Z2871⟩⟩,⟨⟨(R u100 Z183 100),Z3800,(R (R Z7314 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z967,(R Z4885 u106 106),Z967,Z967⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5725 u106 106),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3080,(R (R Z6399 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z378 u24 24),Z4078,(R (R Z7563 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1334 90),Z5051,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2515 49),Z5918,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),Z6608,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4311 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5219 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z6090,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3399,Z6785,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7131,(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4748,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2087,(R (R Z5479 u38 38) u102 102),Z2087,Z2087⟩,⟨(R u49 Z2929 49),Z6284,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R (R Z7409 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1046,(R Z4924 u20 20),Z1046,Z1046⟩,⟨Z2342,(R (R Z5793 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3124,Z6444,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4172,Z7744,(R u65 Z440 65)⟩,⟨(R Z1392 u92 92),(R (R (R Z5079 u38 38) u86 86) u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2537 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z6659,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4448,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),(R Z5264 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6134,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R Z6819 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R (R Z7205 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4786 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,(R (R Z5622 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2982,Z6344,Z2982,Z2982⟩⟩,⟨⟨Z284,Z3881,(R (R (R Z7509 u24 24) u88 88) u92 92),Z284⟩,⟨Z1148,(R Z4951 u86 86),Z1148,Z1148⟩,⟨Z2377,(R (R Z5809 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3183,Z6539,Z3183,Z3183⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4228 u20 20) u106 106),Z7804,(R Z483 u26 26)⟩,⟨(R u94 Z1481 94),Z5136,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2570 113),Z6008,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3295 127),Z6703,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4546,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5291 u20 20),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2768,Z6162,Z2768,Z2768⟩,⟨Z3524,(R (R Z6887 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7254,(R u65 Z128 65)⟩,⟨(R Z913 u86 86),(R (R Z4850 u38 38) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2214 u44 44),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4014 u38 38) u102 102),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R (R Z5024 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5833,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6576 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4268 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5178,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6036,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z6751,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4620 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1922 u102 102),(R Z5352 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6196,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R (R Z6955 u24 24) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7085 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4710,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2038,(R (R Z5399 u86 86) u106 106),Z2038,Z2038⟩,⟨Z2886,Z6230,Z2886,Z2886⟩⟩,⟨⟨(R u100 Z187 100),Z3820,(R (R Z7319 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z1006,Z4895,Z1006,Z1006⟩,⟨Z2301,(R Z5737 u106 106),Z2301,Z2301⟩,⟨(R Z3092 u44 44),Z6414,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),Z4108,(R Z7574 u92 92),(R Z401 u104 104)⟩,⟨Z1344,(R (R Z5057 u20 20) u86 86),Z1344,Z1344⟩,⟨(R u113 Z2525 113),Z5954,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z6619,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z593,Z4340,Z593,Z593⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5239 u20 20),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2685 100),Z6102,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3418,(R (R Z6796 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7139,(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R (R Z4759 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2104,(R (R Z5589 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R (R Z7491 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),(R (R Z4930 u20 20) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2347,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R Z6460 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4190 u20 20) u86 86),(R Z7753 u104 104),(R u65 Z449 65)⟩,⟨Z1404,(R Z5095 u106 106),Z1404,Z1404⟩,⟨(R u49 Z2542 49),(R Z5982 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z6668,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4478 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),Z6139,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z6847,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R (R Z7209 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4792 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2146,(R Z5636 u106 106),Z2146,Z2146⟩,⟨(R Z2990 u26 26),(R (R Z6352 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3885,(R (R Z7523 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,Z4987,Z1168,Z1168⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5813 u38 38) u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3191,Z6548,Z3191,Z3191⟩⟩,⟨⟨(R u90 Z491 90),(R Z4240 u20 20),(R Z7822 u104 104),(R u90 Z491 90)⟩,⟨(R u94 Z1529 94),(R (R Z5157 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2574 113),Z6016,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3299 127),Z6713,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1887,(R (R Z5297 u20 20) u106 106),Z1887,Z1887⟩,⟨(R Z2778 u38 38),Z6168,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3534,(R (R Z6903 u24 24) u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7274 u104 104),Z146⟩,⟨Z937,(R (R Z4868 u38 38) u102 102),Z937,Z937⟩,⟨(R u108 Z2224 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),(R (R Z6378 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),(R (R Z7545 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z5028 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2475 u44 44),(R Z5847 u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u94 Z3218 94),Z6586,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4284 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5187,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6050,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z6757 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1980,(R Z5361 u86 86),Z1980,Z1980⟩,⟨(R u127 Z2840 127),Z6202,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z6972 u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7021 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4648,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1993,(R Z5370 u86 86),Z1993,Z1993⟩,⟨(R u127 Z2850 127),Z6210,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3771,(R (R Z7293 u24 24) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z950,(R (R Z4873 u38 38) u102 102),Z950,Z950⟩,⟨(R u108 Z2274 108),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4038,(R (R (R Z7551 u24 24) u88 88) u104 104),Z349⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5034,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2492 108),Z5856,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u94 Z3223 94),Z6594,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4298 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5197 u20 20) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2652,Z6067,Z2652,Z2652⟩,⟨Z3375,Z6763,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R (R Z7091 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z758,(R Z4734 u20 20),Z758,Z758⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5414 u86 86),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6248 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R (R Z7401 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1020 u92 92),Z4909,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2326,Z5749,Z2326,Z2326⟩,⟨(R Z3097 u44 44),(R Z6424 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z406,(R Z4128 u86 86),(R Z7651 u92 92),Z406⟩,⟨Z1381,(R (R Z5066 u20 20) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z5962,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6630 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4360,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u100 Z1754 100),(R Z5246 u20 20),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2691,(R (R Z6114 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3439,(R (R Z6802 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7162,(R u65 Z63 65)⟩,⟨(R u79 Z790 79),(R Z4771 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2122,Z5604,Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6318,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,Z3868,(R (R Z7500 u24 24) u88 88),Z249⟩,⟨Z1083,(R Z4939 u86 86),Z1083,Z1083⟩,⟨Z2354,(R (R Z5802 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z6478 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z460,(R Z4208 u20 20),Z7767,Z460⟩,⟨Z1464,Z5124,Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z5995,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3272 63),Z6691,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z676,Z4504,Z676,Z676⟩,⟨(R u100 Z1847 100),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z6870,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7218,(R u1 Z104 1)⟩,⟨(R (R Z886 u20 20) u26 26),Z4827,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2158 u44 44),Z5647,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3002,(R (R Z6363 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z3986 u86 86),(R (R Z7529 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),Z5004,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5818 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3201 u30 30),Z6564,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z512,(R Z4248 u20 20),Z7852,Z512⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5162 u38 38) u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2594,Z6026,Z2594,Z2594⟩,⟨Z3319,Z6731,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4604 u38 38) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1896 u38 38),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6179 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3543,(R (R Z6946 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7043,(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),Z2016,Z2016⟩,⟨Z2860,Z6219,Z2860,Z2860⟩⟩,⟨⟨Z175,Z3794,(R (R Z7311 u24 24) u88 88),Z175⟩,⟨Z964,Z4877,Z964,Z964⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5722 u38 38) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3068,(R (R Z6394 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z366,(R Z4054 u20 20),(R (R Z7556 u24 24) u88 88),Z366⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5041 u106 106),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u49 Z2509 49),Z5869,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6600,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z567,(R Z4305 u86 86),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5206 u20 20) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6079,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3393,Z6770,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7108 u92 92),Z35⟩,⟨(R u15 Z762 15),(R (R Z4742 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6268 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R (R Z7405 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1025,Z4917,Z1025,Z1025⟩,⟨Z2338,(R (R Z5790 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u108 Z3111 108),Z6436,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4156 u38 38) u102 102),(R Z7684 u92 92),(R u1 Z426 1)⟩,⟨(R Z1388 u92 92),(R Z5072 u20 20),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2534 113),Z5970,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z6649 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4434 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1783,Z1783⟩,⟨Z2700,(R Z6124 u92 92),Z2700,Z2700⟩,⟨Z3458,(R Z6806 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,(R (R Z7188 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z794 79),(R Z4778 u20 20),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2134 u106 106),(R (R (R Z5618 u38 38) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6336,Z2965,Z2965⟩⟩,⟨⟨(R Z270 u38 38),Z3878,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R Z270 u38 38)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4948 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2361,(R (R Z5806 u38 38) u102 102),Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z6492 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4220 u20 20) u38 38) u102 102),Z7786,(R Z480 u26 26)⟩,⟨(R Z1470 u30 30),Z5132,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),Z6000,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z6698,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4530,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5286 u20 20),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2745 113),Z6156,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z6882,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7234 u92 92),(R u65 Z118 65)⟩,⟨(R u90 Z904 90),(R (R Z4840 u38 38) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2210 u44 44),Z5651,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3012 u106 106),(R (R Z6368 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4000,(R (R Z7536 u24 24) u88 88),(R u15 Z317 15)⟩,⟨Z1248,(R (R Z5021 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z6571,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R Z4264 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6032,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z6747,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4612 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1918 u102 102),(R Z5348 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6186 u92 92),Z2806,Z2806⟩,⟨Z3561,(R (R Z6951 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7068 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z6226,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z184,Z3810,(R (R Z7316 u24 24) u88 88),Z184⟩,⟨Z969,(R Z4886 u106 106),Z969,Z969⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5728,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3082,(R (R Z6400 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z380,(R (R Z4086 u38 38) u102 102),(R (R Z7564 u24 24) u88 88),Z380⟩,⟨(R (R u90 Z1338 90) u92 92),Z5052,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2518 49),Z5930,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z6615,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4320,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5221 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6091,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3412,Z6789,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7133,(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4749,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,(R Z5489 u106 106),Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z6288,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R Z7410 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1048,(R Z4926 u20 20),Z1048,Z1048⟩,⟨Z2343,(R (R Z5794 u38 38) u102 102),Z2343,Z2343⟩,⟨(R u63 Z3125 63),Z6446,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4176,Z7747,(R u65 Z441 65)⟩,⟨Z1393,(R Z5084 u86 86),Z1393,Z1393⟩,⟨(R u113 Z2538 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),Z6660,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4454,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R Z5265 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z6135,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R Z6826 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R (R Z7206 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4787 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,(R (R Z5623 u38 38) u102 102),Z2143,Z2143⟩,⟨Z2986,Z6346,Z2986,Z2986⟩⟩,⟨⟨(R Z294 u86 86),Z3882,(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z4957 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2378,(R (R Z5810 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3185,Z6540,Z3185,Z3185⟩⟩,⟨⟨(R Z484 u26 26),(R Z4230 u20 20),Z7807,(R Z484 u26 26)⟩,⟨(R u94 Z1482 94),(R (R Z5139 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2571 113),Z6013,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3296 127),Z6706,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4590 u38 38) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5294 u20 20) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2774 u38 38),Z6163,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3527,(R Z6889 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z7255,(R u65 Z130 65)⟩,⟨Z917,Z4855,Z917,Z917⟩,⟨(R u108 Z2217 108),(R (R Z5675 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3025 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4016 u38 38) u102 102),(R (R Z7542 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R (R Z5025 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5834,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z6578,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5180,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),Z6040,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3333,Z6754,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z728 15),(R Z4621 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z5355 u86 86),Z1923,Z1923⟩,⟨Z2829,Z6198,Z2829,Z2829⟩,⟨Z3582,(R (R Z6956 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7086 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4712,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,(R (R Z5400 u86 86) u106 106),Z2039,Z2039⟩,⟨Z2896,Z6232,Z2896,Z2896⟩⟩,⟨⟨Z188,Z3823,(R (R Z7336 u92 92) u104 104),Z188⟩,⟨Z1012,Z4898,Z1012,Z1012⟩,⟨Z2303,Z5738,Z2303,Z2303⟩,⟨Z3093,Z6416,Z3093,Z3093⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4110,(R (R Z7645 u92 92) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R Z5058 u20 20),Z1355,Z1355⟩,⟨(R u113 Z2526 113),Z5955,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z6622,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4344 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5240 u20 20) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z6103,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3420,(R (R Z6797 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7146,(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4760,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2107,Z5595,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6298,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R (R Z7492 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),(R Z4933 u20 20),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2348,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z6464 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4192 u20 20) u86 86),Z7755,(R u65 Z450 65)⟩,⟨Z1413,Z5099,Z1413,Z1413⟩,⟨(R u49 Z2543 49),(R Z5984 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),Z6669,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4480 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1800 100),(R (R (R (R Z5278 u20 20) u38 38) u102 102) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),Z6140,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z6852,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R (R Z7211 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4795 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2153,(R Z5637 u106 106),Z2153,Z2153⟩,⟨(R Z2991 u26 26),(R (R (R Z6353 u24 24) u88 88) u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3886,(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,Z4988,Z1171,Z1171⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5814 u38 38) u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3194,Z6555,Z3194,Z3194⟩⟩,⟨⟨(R u90 Z497 90),(R Z4242 u20 20),(R Z7827 u104 104),(R u90 Z497 90)⟩,⟨(R u94 Z1530 94),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2575 113),Z6018,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3300 127),Z6714,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1891,(R Z5303 u20 20),Z1891,Z1891⟩,⟨Z2781,Z6172,Z2781,Z2781⟩,⟨Z3536,(R Z6905 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z152,Z3764,Z7279,Z152⟩,⟨(R Z940 u20 20),(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2225 108),Z5700,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),(R (R Z6379 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4028,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1280,(R Z5029 u106 106),Z1280,Z1280⟩,⟨(R Z2476 u44 44),(R Z5848 u106 106),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3219 94),Z6587,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4288 u86 86) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,Z5188,Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R Z6054 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3355,Z6758,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z733 15),Z4634,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1983,(R Z5362 u86 86),Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z6203,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,(R (R Z6975 u92 92) u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7023,(R u1 Z6 1)⟩,⟨(R u79 Z742 79),(R Z4658 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,(R Z5371 u86 86),Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6211,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3773,(R (R Z7307 u24 24) u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z951,(R (R Z4874 u38 38) u102 102),Z951,Z951⟩,⟨(R u108 Z2275 108),(R (R Z5719 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,Z4040,(R (R Z7553 u24 24) u88 88),Z353⟩,⟨(R u90 Z1322 90),(R Z5038 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2493 108),Z5863,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3224,Z6595,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z4299 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2658,Z6068,Z2658,Z2658⟩,⟨Z3378,(R (R Z6765 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R (R Z7092 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4736,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5417 u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6256,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R (R Z7402 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4910,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2327,Z5750,Z2327,Z2327⟩,⟨(R u108 Z3100 108),Z6426,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R (R Z7669 u92 92) u104 104),(R u1 Z408 1)⟩,⟨Z1382,(R Z5069 u20 20),Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z5963,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6632 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4368,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5249 u20 20) u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u100 Z2692 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3451,(R (R Z6803 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,Z7169,(R u65 Z64 65)⟩,⟨(R u79 Z791 79),(R Z4773 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2130 u106 106),Z5605,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),(R Z6322 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z3873,(R (R (R Z7502 u24 24) u88 88) u92 92),Z258⟩,⟨Z1086,(R Z4940 u86 86),Z1086,Z1086⟩,⟨Z2355,(R (R Z5803 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z6480 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z463,(R Z4210 u20 20),Z7768,Z463⟩,⟨Z1465,Z5125,Z1465,Z1465⟩,⟨(R u49 Z2548 49),Z5996,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3273 63),Z6694,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,Z4512,Z682,Z682⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2739 113),Z6148,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z6873,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7221,(R u65 Z115 65)⟩,⟨(R Z887 u20 20),(R (R Z4829 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2159 u44 44),Z5648,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3004 90),(R (R Z6364 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3987 u86 86),(R (R Z7530 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5008,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2401,(R Z5819 u106 106),Z2401,Z2401⟩,⟨(R Z3202 u30 30),Z6566,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4252 u20 20),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5163 u38 38) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2595 49),Z6028,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3320,(R (R Z6734 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4606 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1911,(R Z5340 u86 86),Z1911,Z1911⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6180 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3553,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7047,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4680,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2022,(R (R (R Z5384 u38 38) u86 86) u102 102),Z2022,Z2022⟩,⟨Z2865,Z6220,Z2865,Z2865⟩⟩,⟨⟨(R u100 Z177 100),Z3795,(R (R Z7312 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z965,Z4878,Z965,Z965⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5723 u38 38) u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3071,(R (R Z6395 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),(R Z4056 u20 20),(R (R Z7561 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5042,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2513 49),Z5882,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3237 63),(R Z6604 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,(R Z4307 u86 86),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5207 u20 20) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6080,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3395,Z6771,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7114 u92 92),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4743,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,(R (R Z5477 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z6272,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R (R Z7407 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1037,Z4919,Z1037,Z1037⟩,⟨Z2339,(R (R Z5791 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u108 Z3114 108),Z6438,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,Z7739,(R u65 Z434 65)⟩,⟨(R Z1389 u92 92),(R Z5075 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2535 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z6652 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4436 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),(R Z5260 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2701 49),Z6131,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z6812,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R (R Z7202 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z810,(R Z4782 u20 20),Z810,Z810⟩,⟨Z2135,(R (R Z5619 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2971,Z6338,Z2971,Z2971⟩⟩,⟨⟨(R Z272 u38 38),Z3879,(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z272 u38 38)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4949 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2364,(R (R Z5807 u38 38) u102 102),Z2364,Z2364⟩,⟨Z3177,Z6535,Z3177,Z3177⟩⟩,⟨⟨Z481,(R Z4224 u20 20),Z7793,Z481⟩,⟨(R Z1471 u30 30),Z5133,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2568 113),Z6006,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z6700,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4532,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5289 u20 20),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2750,Z6158,Z2750,Z2750⟩,⟨Z3517,Z6883,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7251,(R u65 Z126 65)⟩,⟨(R u90 Z905 90),Z4845,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z2211 u44 44),(R (R Z5654 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,(R (R Z6370 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z318 15),Z4004,(R (R Z7537 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1254,(R (R (R Z5022 u38 38) u102 102) u106 106),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5827,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),Z6572,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4265 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5169,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),Z6034,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z6749,Z3326,Z3326⟩⟩,⟨⟨Z719,(R (R Z4614 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1919 u102 102),(R Z5350 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6188 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3572,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R Z7082 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4700,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z5388 u38 38) u86 86) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),Z6227,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u100 Z185 100),Z3811,(R (R Z7317 u24 24) u88 88),(R u100 Z185 100)⟩,⟨Z999,(R Z4887 u106 106),Z999,Z999⟩,⟨Z2295,Z5730,Z2295,Z2295⟩,⟨Z3086,Z6411,Z3086,Z3086⟩⟩,⟨⟨Z390,(R (R Z4088 u38 38) u102 102),(R (R Z7565 u24 24) u88 88),Z390⟩,⟨Z1341,Z5053,Z1341,Z1341⟩,⟨(R u49 Z2520 49),Z5939,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3247 63),Z6616,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4334 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5236 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,Z6095,Z2682,Z2682⟩,⟨Z3413,(R (R Z6793 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7135,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4750,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R Z5490 u106 106),Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R Z7416 u104 104),(R u65 Z232 65)⟩,⟨Z1065,(R (R (R Z4928 u20 20) u38 38) u102 102),Z1065,Z1065⟩,⟨Z2344,(R (R Z5795 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6448,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4180,(R Z7750 u104 104),(R u65 Z446 65)⟩,⟨Z1400,(R Z5085 u86 86),Z1400,Z1400⟩,⟨(R u113 Z2540 113),Z5978,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6663,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1796 100),(R Z5266 u20 20),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2712 49),Z6136,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z6842,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R (R Z7207 u24 24) u88 88),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4788 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,Z5630,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z6348,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),(R (R Z4982 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2384,(R (R Z5811 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3188,(R Z6544 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R Z485 u26 26),(R Z4232 u20 20),Z7814,(R Z485 u26 26)⟩,⟨Z1499,Z5144,Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6014,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z6710,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,(R (R Z4592 u38 38) u102 102),Z702,Z702⟩,⟨Z1871,(R (R Z5295 u20 20) u106 106),Z1871,Z1871⟩,⟨Z2775,Z6164,Z2775,Z2775⟩,⟨Z3528,Z6891,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7256,Z139⟩,⟨Z934,Z4856,Z934,Z934⟩,⟨(R u108 Z2218 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3030 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R (R Z7543 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R (R Z5026 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z6579,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4279 u38 38) u86 86) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5183,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6042,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3341,Z6755,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),(R Z4624 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R Z5357 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6199,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,(R (R Z6957 u24 24) u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7087 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4720,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,(R Z5404 u86 86),Z2040,Z2040⟩,⟨(R Z2906 u104 104),(R (R Z6238 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z194,Z3826,Z7369,Z194⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4904 u20 20),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2304,Z5743,Z2304,Z2304⟩,⟨(R Z3094 u44 44),Z6418,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4112,(R Z7646 u92 92),(R (R Z403 u88 88) u104 104)⟩,⟨Z1356,(R Z5060 u20 20),Z1356,Z1356⟩,⟨(R u113 Z2527 113),Z5956,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z6623,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4348,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5243 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2688,Z6104,Z2688,Z2688⟩,⟨Z3432,(R (R Z6798 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7152 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z4763,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2108,(R (R Z5599 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6304 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R Z4934 u20 20),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2349,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4196 u20 20),Z7758,(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5116,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2544 49),Z5991,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z6670,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4488 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z6142 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z6855,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R (R Z7212 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4797 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2154,Z5638,Z2154,Z2154⟩,⟨Z2992,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3976,(R (R Z7525 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R (R Z4993 u38 38) u102 102),Z1174,Z1174⟩,⟨(R Z2397 u106 106),(R (R Z5815 u38 38) u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3198,Z6556,Z3198,Z3198⟩⟩,⟨⟨(R u90 Z499 90),(R Z4243 u20 20),(R Z7829 u104 104),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5159 u38 38) u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2576 113),Z6019,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3316,(R (R Z6717 u24 24) u88 88),Z3316,Z3316⟩⟩,⟨⟨Z708,(R (R Z4598 u38 38) u102 102),Z708,Z708⟩,⟨(R Z1892 u38 38),(R Z5307 u20 20),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2790,Z6176,Z2790,Z2790⟩,⟨Z3538,Z6913,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3765,Z7290,(R Z162 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z4870 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2229,Z5703,Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R (R Z6380 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u79 Z343 79)⟩,⟨Z1287,Z5030,Z1287,Z1287⟩,⟨(R Z2477 u44 44),Z5853,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3220,Z6588,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R Z4292 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5190,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),(R Z6056 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,Z6760,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),Z4636,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1984,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1984,Z1984⟩,⟨(R u127 Z2846 127),Z6204,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3594,(R Z6979 u92 92),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32790 ok32790)
